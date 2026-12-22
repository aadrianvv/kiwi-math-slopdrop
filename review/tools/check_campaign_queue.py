#!/usr/bin/env python3
"""Read-only consistency gate for the December 16–20 integration campaign."""
import csv
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DIR = ROOT / 'integration/campaign-dec16'
REFEREE_HASH = '67e0ad510ce89027a9a5f739acc47891b74ad7780dde5a6d0af1e2bd4370ecd2'
KEYS = ['id','tie_size','contribution','tier','tier_name','field','shelf','catalog_id','project_part','review','status','report','path']

def records(path):
    with path.open(encoding='utf8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

def main():
    if not DIR.exists():
        return
    queue=records(DIR/'queue.tsv')
    expected={f'K{i:04d}' for i in range(1,1698)}|{f'F{i:02d}' for i in range(1,14)}
    by_k={x['docket_id']:x for x in queue}
    require(len(queue)==len(by_k)==1710 and set(by_k)==expected,'Campaign docket census changed')
    require(digest('\n'.join('\t'.join([x['docket_id'],x['referee_tier'],x['referee_after']]) for x in sorted(queue,key=lambda r:r['docket_id'])))==REFEREE_HASH,'Immutable referee anchors changed')
    ranking=records(ROOT/'integration/ranking.tsv'); rank={x['id']:x for x in ranking}; subjects={x['id'] for x in records(ROOT/'integration/subjects.tsv')}
    known={key for x in ranking for key in (x['id'],x['catalog_id'],x['project_part']) if key}
    admitted={}
    for q in queue:
        k, status, public=q['docket_id'],q['review_status'],q['public_id']
        if (q['revised_tier'],q['revised_after'])!=(q['referee_tier'],q['referee_after']):
            require(q['override_reason'],f'Unexplained anchor override: {k}')
        if status in ('admitted','admitted_rescoped'):
            require(re.fullmatch(r'S\d{4,}',public) is not None and public not in admitted and public in rank and public in subjects,f'Invalid admitted leader: {k}')
            require(rank[public]['path']==q['publication_path'] and rank[public]['tier']==q['revised_tier'],f'Ranked scope/path or tier mismatch: {k}')
            admitted[public]=k
        elif status in ('grouped','upgraded','excluded_duplicate'):
            require(public in known,f'Resolved companion has no live host: {k}')
            t=q['target']; require(t in known or (t in by_k and by_k[t]['public_id']==public),f'Resolved target mismatch: {k}')
        else:
            require(not public and not q['publication_path'],f'Pending, held or excluded row has a public rank: {k}')
    require(set(admitted)=={x['id'] for x in ranking if re.fullmatch(r'S\d{4,}',x['id'])},'New S keys not matched one-to-one to admitted leaders')
    original=records(DIR/'incumbents.tsv'); orig={x['id']:x['sha256'] for x in original}
    require(len(original)==len(orig)==831,'Incumbent census changed')
    removal_log=records(DIR/'incumbent-review-dispositions.tsv') if (DIR/'incumbent-review-dispositions.tsv').exists() else []
    removed={}
    for x in removal_log:
        k=x['incumbent_id']
        require(k in orig and k not in removed and k not in rank and x['prior_sha256']==orig[k] and ((x['disposition']=='excluded_duplicate' and x['target_id'] in rank) or (x['disposition']=='excluded_prior' and not x['target_id'])) and x['reason'] and (ROOT/x['archive_path']).is_file() and (ROOT/x['assessment']).is_file(),f'Invalid incumbent duplicate disposition: {k}')
        removed[k]=x
    require([x['id'] for x in ranking if x['id'] in orig]==[x['id'] for x in original if x['id'] not in removed],'Incumbent order changed')
    logged={x['incumbent_id']:x for x in records(DIR/'incumbent-upgrades.tsv')}
    review_log={x['incumbent_id']:x for x in records(DIR/'incumbent-review-updates.tsv')} if (DIR/'incumbent-review-updates.tsv').exists() else {}
    for x in ranking:
        k=x['id']
        if k not in orig:continue
        h=digest('\t'.join(x[key] for key in KEYS)); expected_hash=orig[k]
        if h!=expected_hash:
            u=logged.get(k)
            upgrade_ok=u is not None and u['prior_sha256']==expected_hash and u['revised_sha256']==h and u['reason'] and u['docket_id'] in by_k and by_k[u['docket_id']]['review_status']=='upgraded' and by_k[u['docket_id']]['public_id']==k
            a=review_log.get(k)
            review_ok=a is not None and a['prior_sha256']==expected_hash and a['revised_sha256']==h and a['reason'] and a['report']==x['report'] and bool(x['review']) and bool(x['report']) and (ROOT/x['report']).is_file()
            require(upgrade_ok or review_ok,f'Undocumented incumbent change: {k}')
    source_inventory=DIR/'sources.tsv'
    if source_inventory.exists():
        require(hashlib.sha256(source_inventory.read_bytes()).hexdigest()=='e04f3b8093ca822376891c6773c958a242f5e2c8e3e4002002a44f91d8514fe8','Immutable campaign source list changed')
        sources=records(source_inventory); source_map={x['source_path']:x for x in sources}
        require(len(sources)==len(source_map)==3646,'Dated campaign source-file census changed')
        require(all(q in by_k for x in sources for q in x['docket_ids'].split()),'Source crosswalk points to an unknown docket')
        imported=records(ROOT/'integration/files.tsv'); count=set()
        for f in imported:
            if f['source_path'] not in source_map:continue
            source=source_map[f['source_path']]
            require(f['source_blob']==source['source_blob'],f"Source hash mismatch: {f['source_path']}")
            count.add(f['source_path'])
        print(f'Campaign source census: {len(count)} of 3646 source files have a tracked published copy or derived replay')
    if (DIR/'source-dates.tsv').exists():
        require(hashlib.sha256((DIR/'source-dates.tsv').read_bytes()).hexdigest()=='7bd4e49d03058fa26b9a24743cdeb5ff6e7717bb2785fee29f17b38db214657e','Immutable campaign timestamp table changed')
        require(hashlib.sha256((DIR/'incumbent-dates.tsv').read_bytes()).hexdigest()=='8e811464c4f5b3c16e967344a205133d6f85b50f7a4ad67a506d17f130faf7c2','Immutable incumbent timestamp table changed')
        dates=records(DIR/'source-dates.tsv'); inc_dates=records(DIR/'incumbent-dates.tsv')
        require(len(dates)==3646 and {x['source_path'] for x in dates}==set(source_map),'Source date census mismatch')
        require(len(inc_dates)==831 and {x['id'] for x in inc_dates}==set(orig),'Incumbent date census mismatch')
        from build_campaign_provenance import build
        require(records(DIR/'ranked-source-dates.tsv')==build(),'Stale ranked source timestamp crosswalk; regenerate')
    print(f'Checked all 1710 campaign decisions, {len(admitted)} admitted leaders, and {831-len(removed)} retained incumbent positions, {len(removed)} documented prior/duplicate archives')

if __name__=='__main__':
    main()
