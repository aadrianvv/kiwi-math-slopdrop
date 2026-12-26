#!/usr/bin/env python3
"""Independent all-target certificate at n=26 (ordinary integer Python, not Lean).
Run next to verify_spectral_inputs.py with the same optional formalization path."""
if not __debug__:
    raise SystemExit("Checks require ordinary Python, without -O.")
from verify_spectral_inputs import P,src,U,order,val,X,sq,trans,wgt,factorial
from collections import Counter
N=factorial(26)
approved=set(P);seen=set()
def coeff(c):return X(c)**2+X(sq(c)),X(c)**2-X(sq(c))
for c,w,a,b in order:
    assert c in approved and c not in seen and w==wgt(c) and (a,b)==coeff(c)
    seen.add(c)
# Nonzero classes absent from the repository prefix, ordered by max signed energy.
rest=[]
for c in P:
    a,b=coeff(c)
    if c not in seen and (a or b):
        rest.append((c,wgt(c),a,b))
rest.sort(key=lambda e:-e[1]*max(e[2]**2,e[3]**2))
whole=order+rest
assert len({r for r,_,_,_ in whole})==len(whole)
assert tuple(sum(w*e[i]**2 for e in whole for w in [e[1]]) for i in [2,3])==U
counts=Counter();special=[]
for v in P:
    turn=len(v)>v[0];u=trans(v) if turn else v
    def y(c):return val(u,c)*((-1)**(26+len(c)) if turn else 1)
    if len(v)==1 or v[0]==1 or len(v)==2 and v[1]<=2:
        r=[sum(w*e[i]*y(e[0]) for e in whole for w in [e[1]]) for i in [2,3]]
        assert all(z%(2*N)==0 for z in r)
        a,b=[z//(2*N) for z in r]
        if v[0]==1:assert sorted([a,b])==[0,1]
        else:assert a>0 and b==0
        special.append((v,a,b))
        continue
    e1=e2=ey=r1=r2=0
    for j,(c,w,a,b) in enumerate(whole,1):
        z=y(c)
        r1+=w*a*z;r2+=w*b*z;ey+=w*z*z;e1+=w*a*a;e2+=w*b*b
        if r1>0 and r2>0 and (U[0]-e1)*(N-ey)<r1*r1 and (U[1]-e2)*(N-ey)<r2*r2:
            counts[j]+=1;break
    else:raise AssertionError(('unclosed nonexceptional target',v))
assert sum(counts.values())==2432 and len(special)==4
assert sum(v for j,v in counts.items() if j<=298)==2421
assert max(counts)==1170
print("Positive in BOTH exchange sectors:",sum(counts.values()),"of 2432 required; original 298-class prefix suffices for 2421.")
print("Remaining eleven pass with extended class ordering; maximum prefix:",max(counts))
print("Exempt partitions (true symmetric, exterior multiplicities):",special)
print("Reproducible mathematical/numerical check only; not a native Lean badge.")
