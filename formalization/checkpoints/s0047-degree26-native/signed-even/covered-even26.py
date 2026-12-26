#!/usr/bin/env python3
"""Regenerate the target domain of the fixed S26 even-prefix transpose theorem."""
import argparse, ast, collections, csv, hashlib, itertools, re, sys
from pathlib import Path
from typing import Iterator

def partitions(n: int, cap: int) -> Iterator[tuple[int,...]]:
    if n == 0:
        yield ()
    for first in range(1, min(n,cap)+1):
        for rest in partitions(n-first,first):
            yield (first,)+rest

def transpose(shape):
    return tuple(sum(row>j for row in shape) for j in range(shape[0]))

def original(shape):
    return 7 <= len(shape) <= 22 and 1 < shape[0] < max(2,shape[1])+4

def parts(lean_source: Path):
    raw=lean_source.read_text()
    m=re.search(r'^def limit.*? #(.+?) v\)\.toNat',raw,re.M)
    if not m:raise ValueError('Missing fixed class-budget table')
    cap=dict(ast.literal_eval(m[1]))
    def code(v):return sum(1<<(x-1) for x in itertools.accumulate(v))
    rows=list(partitions(26,26));direct={v for v in rows[287:] if original(v)}
    short={v for v in direct if cap[code(v)]<=7};mirror={transpose(v) for v in short}
    if (len(rows),len(cap),len(direct),len(short),len(direct&mirror),len(mirror-direct),len(direct|mirror)) != (2436,1110,830,821,213,608,1438):
        raise ValueError('The source/domain does not match the fixed theorem.')
    sectors=collections.Counter('first-row strip' if v[0]>=max(2,v[1])+4 else '3–6 rows' if 3<=len(v)<=6 else 'other' for v in mirror-direct)
    if sectors!={'first-row strip':417,'3–6 rows':191}:
        raise ValueError('Different disjoint gain by target shape')
    return [(i+1,' '.join(map(str,v)),v in direct,v in mirror,cap[code(v)] if v in direct else '',cap[code(transpose(v))] if v in mirror else '') for i,v in enumerate(rows) if v in direct or v in mirror]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--formalization',required=True,type=Path);a=p.parse_args()
    w=csv.writer(sys.stdout,lineterminator='\n');w.writerow(('catalogue_index_1based','target_partition','original_830_gate','by_even_transpose','original_prefix','transposed_witness_prefix'))
    w.writerows(parts(a.formalization/'KiwiLean/S0047/Finite26SuffixInputs.lean'))
