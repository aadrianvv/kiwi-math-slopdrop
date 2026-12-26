#!/usr/bin/env python3
"""List the exact target partitions for one fixed S_26 theorem.
This is a catalogue of the statement's domain, not an independent proof of
multiplicities. Check the linked Lean endpoint to verify the assertion.
"""
import argparse
import csv
from collections import Counter
import sys

def partitions(total, cap):
    if not total:
        yield ()
    else:
        for first in range(1, min(total, cap)+1):
            for rest in partitions(total-first, first):
                yield (first,)+rest

def sector(shape):
    w, h = shape[0], len(shape)
    r = shape[1] if h > 1 else 0
    if w == 1: return 'sign-location', 'sign occurs once in its prescribed sector'
    if h == 1 or h == 2 and r <= 2: return 'near-row', 'symmetric only'
    if h == 2: return 'two-row', 'both positive'
    if w >= max(2, r)+4: return 'first-row-strip', 'both positive'
    if h <= 6: return 'low-boundary', 'both positive'
    if h >= 23: return 'tall-boundary', 'both positive'
    return 'spectral', 'both positive'

def entries(mode):
    rows = list(partitions(26,26))
    counts = Counter(sector(shape)[0] for shape in rows)
    expected = {'spectral':1110, 'first-row-strip':989,'low-boundary':316,'two-row':11,
                'tall-boundary':6,'near-row':3,'sign-location':1}
    if counts != expected or len(rows) != len(set(rows)):
        raise ValueError('The fixed partition catalogue failed its check.')
    covered=[]
    for i, shape in enumerate(rows):
        family, claim=sector(shape)
        if mode!='optimal' and family!='spectral':continue
        if mode=='first128' and not 287<=i<415:continue
        if mode=='suffix' and i<287:continue
        covered.append((i+1, ' '.join(map(str,shape)), family, claim))
    if len(covered) != {'first128':127,'suffix':830,'spectral':1110,'optimal':2436}[mode]:
        raise ValueError('The fixed theorem domain failed its count.')
    return covered

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('scope',choices=['first128','suffix','spectral','optimal'])
    a=p.parse_args()
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['catalogue_index_1based','partition','case','assertion'])
    w.writerows(entries(a.scope))
