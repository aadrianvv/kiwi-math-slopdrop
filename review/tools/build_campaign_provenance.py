#!/usr/bin/env python3
"""Join admitted campaign contributions with their exact archived source timestamps."""
import csv,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
DIR=ROOT/'integration/campaign-dec16'
def rows(p):
    with p.open(encoding='utf8',newline='') as f:return list(csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE))
def build():
    source_map={x['source_path']:x for x in rows(DIR/'source-dates.tsv')};files=rows(ROOT/'integration/files.tsv');rank=rows(ROOT/'integration/ranking.tsv');primary={x['primary_ids']:x for x in files if x['role']=='Primary' and re.fullmatch(r'S\d{4,}',x['primary_ids'])};out=[]
    for r in rank:
        k=r['id']
        if not re.fullmatch(r'S\d{4,}',k):continue
        f=primary[k];source=source_map[f['source_path']];out.append(dict(id=k,publication_path=r['path'],source_blob=f['source_blob'],**source))
    if len(primary)!=len(out):raise ValueError('Missing ranked source-date rows')
    return out

def main():
    if not (DIR/'source-dates.tsv').exists():return
    out=build();keys=list(out[0]);(DIR/'ranked-source-dates.tsv').write_text('\t'.join(keys)+'\n'+'\n'.join('\t'.join(r[k] for k in keys) for r in out)+'\n',encoding='utf8')
if __name__=='__main__':main()
