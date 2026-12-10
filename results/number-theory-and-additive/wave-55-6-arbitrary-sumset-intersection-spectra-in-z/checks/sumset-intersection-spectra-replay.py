#!/usr/bin/env python3
"""Check bounded pieces of the packet, padding, and digit arguments."""
from itertools import product

def sumset(k,A):
    r={0}
    for _ in range(k):
        r={a+b for a in r for b in A}
    return r

num=0
for h in range(2,34):
    x=h+1
    D={0,1}|set(range(h+2,3*h+4))
    prev=[{0}]
    for k in range(1,2*h+8): prev.append({a+b for a in prev[-1] for b in D})
    for k in range(1,len(prev)):
        c={t*x+b for t in range(k//h+1) for b in prev[k-t*h]}
        assert c == (prev[k]|{x} if k==h else prev[k])
        num+=1
# Independent count-vector check of zero-sum packet escape digits.
packet_checks=0
for h in range(2,6):
    for mults in product(range(4),repeat=h):
        escape=[a-mults[-1] for a in mults[:-1]]
        assert (not any(escape))==(len(set(mults))==1)
        packet_checks+=1
C=[1,1,7,1,1,10,1,1,1,5,1,1]
L=[1]
for j in range(1,len(C)):
    L.append(1+2*(j+1)*sum(C[i]*L[i] for i in range(j)))
for k in range(1,len(C)+1):
    for j in range(k-1,len(C)):
        assert L[j]>2*k*sum(C[i]*L[i] for i in range(j))
print(f"Passed {num} collapsed-order checks, {packet_checks} packet multiplicity checks, and all test digit inequalities.")
