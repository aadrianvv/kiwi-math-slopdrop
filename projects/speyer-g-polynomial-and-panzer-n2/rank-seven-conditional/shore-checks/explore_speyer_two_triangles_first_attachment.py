#!/usr/bin/env python3
"""Compare type-2 two-flag geometry against first-attached pair receivers."""
import random
from verify_speyer_two_triangles_small_geometry import P,ordinary,w2,all_supports,gf2_ranks,dual
from search_speyer_high_score_prefix import bits
from verify_speyer_positive_first_halfline_slice import two_sweeps

def caps(a,q,S,R):
    E=len(R)-1
    D=[sum(1<<j for j,y in enumerate(q) if y==x) for x in sorted(set(q)) if q.count(x)==2]
    selected=[]
    for s in sorted(S[2]):
        H=E^sum(1<<i for i in s)
        L=H-1&H
        while L:
            if all(R[L|1<<j]>R[L] for j in range(len(a)) if not (L>>j)&1):
                g=ordinary(R,0,L)*ordinary(R,L,H)
                if g:
                    rr=[]
                    assert g==1
                    for d in D:
                        Ld=L|d if R[L|d]-R[L]==1 else L
                        Hd=H|d
                        assert ordinary(R,0,Ld)==ordinary(R,Ld,Hd)==1,(a,d,R[d],L,H,Ld,Hd,ordinary(R,0,Ld),ordinary(R,Ld,Hd))
                        assert all(R[Ld|1<<j]>R[Ld] for j in range(len(a)) if not (Ld>>j)&1)
                        assert all(R[Hd|1<<j]>R[Hd] for j in range(len(a)) if not (Hd>>j)&1)
                        rr.append((Ld,Hd))
                    selected.append(((L,H),tuple(rr)))
            L=L-1&H
    assert len(set(W for _,rr in selected for W in rr))==2*len(selected)
    return selected

def test(P,reps,rrng):
    a,q,S=all_supports(P,1);R=dual(gf2_ranks(q))
    C=caps(a,q,S,R)
    fixed=aggregate=0
    for _ in range(reps):
        z=rrng.sample([11**i for i in range(len(a))],len(a))
        L={s:two_sweeps(R,z,*s) for F,rs in C for s in (F,)+rs}
        Z={s:L[s]-sum(L[W] for W in rs) for s,rs in C}
        d=sum(Z.values())
        if max(Z.values(),default=0)>0:
            fixed+=1
            if not getattr(test,'first_fixed',False):
                print("first fixed-flag failure",P,sorted(a,key=lambda x:z[a.index(x)],reverse=True),Z,flush=True)
                test.first_fixed=True
        if d>0:
            aggregate+=1
            print("aggregate first-attachment failure",P,sorted(a,key=lambda x:z[a.index(x)],reverse=True),d,Z,flush=True)
            return len(C),fixed,aggregate
    return len(C),fixed,aggregate
if __name__=="__main__":
    r=random.Random(85512)
    print("sample obstruction",test(P,300,r),flush=True)
    data=[0,0,0]
    F={1,2,3,4,5,8,16,25,32,64}
    for _ in range(50):
        a=set(F)
        while len(a)<14:
            bad=a|{x^y for x in a for y in a if x!=y}
            a.add(r.choice([x for x in range(1,128) if x not in bad]))
        k=test(sorted(a),20,r)
        data=[x+y for x,y in zip(data,k)]
        if k[2]:break
    print("random aggregate totals",data,flush=True)
