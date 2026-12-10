"""Verify every ordered cone of all 11 maximal seven-vertex masks.
Python + NumPy only. All coefficient and AM–GM checks are exact integers.
"""
import json
from pathlib import Path
from itertools import permutations, combinations, combinations_with_replacement
from math import factorial
import numpy as np
Q=list(combinations(range(7),4))
Y=np.array(list(combinations_with_replacement(range(7),4)))+1
exps=np.array([[int(sum(row==i)) for i in range(1,8)] for row in Y])
mult=np.array([np.prod([factorial(int(t)) for t in row]) for row in exps])
X=Y.copy(); idx={tuple(x-1):i for i,x in enumerate(X)}
ct=(X[:,None,:,None]<=Y[None,:,None,:]).sum(axis=2)
kern=np.maximum(0,ct-np.arange(4)[None,None,:]).prod(axis=2).astype(np.int32)
def v(tup):return kern[idx[tuple(sorted(tup))]]
def merge_cert(S,i,j):
    diff=4*v([i,i,i,j])+6*v([i,i,j,j])+4*v([i,j,j,j])
    for q in S:
        if i in q:diff=diff-124*v(q)
        elif j in q:diff=diff+124*v([i if u==j else u for u in q])
    return np.all(diff>=0)
qe={q:i for i,q in enumerate(Q)}
P=np.array([[qe[tuple(sorted(p[i] for i in q))] for q in Q] for p in permutations(range(7))])
kernel=np.stack([v(e) for e in Q])
base=24*(Y.prod(axis=1)-Y[:,0])
W=json.load(open(Path(__file__).resolve().with_name('04h-directed-p4-seven-amgm-witnesses.json')))
used=set(); counts=[0,0,0]
for line in open(Path(__file__).resolve().with_name('04d-directed-p4-seven-canonical.log')).readlines()[1:]:
    m=int(line.split()[0]); inds=[i for i in range(len(Q)) if m>>i&1]
    ranges=np.unique(np.sort(P[:,inds],axis=1),axis=0)
    coeff_raw=base[None,:]-124*kernel[ranges].sum(axis=1)
    assert np.all(coeff_raw % mult[None,:] == 0)
    for t,f in enumerate(coeff_raw//mult[None,:]):
        if np.all(f>=0):
            counts[0]+=1;continue
        S=[Q[q] for q in ranges[t]]
        if any(merge_cert(S,i,j) for i in range(7) for j in range(7) if i!=j):
            counts[1]+=1;continue
        key=f'{m}:{t}';used.add(key)
        resid=f.copy()
        for d,j,k,c in W[key]:
            assert c>0 and j!=k and 0<=min(d,j,k)<=max(d,j,k)<len(Y)
            assert np.array_equal(exps[j]+exps[k],2*exps[d])
            resid[d]+=2*c;resid[j]-=c;resid[k]-=c
        assert np.all(resid>=0),(m,t,resid.min())
        counts[2]+=1
assert used==set(W)
print('Verified chambers:',sum(counts),'(nonnegative, merge, AM–GM):',counts)
