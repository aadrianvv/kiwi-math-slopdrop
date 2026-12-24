#!/usr/bin/env python3
"""Literal incidence and exact dyadic checks for the fixed-degree construction.
Small examples allocate as many auxiliary indices as required, rather than
relying on a sufficiently-large-n asymptotic capacity estimate.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

def chi(x, y):
    return 1-2*((x&y).bit_count()%2)

def W(a):
    a = list(a)
    k = 1
    while k < len(a):
        for j in range(len(a)):
            if not j&k:
                x,y = a[j],a[j+k]
                a[j],a[j+k] = x+y,x-y
        k *= 2
    return a

@lru_cache(None)
def spectrum(f):
    return tuple((i,a) for i,a in enumerate(W(f)) if a)

def pure(m,b,s=1):
    return tuple(int(chi(x,b)==s) for x in range(m))

def paths(r,d):
    bad = []
    orbits = defaultdict(list)
    for b in product(range(1<<r),repeat=d):
        h = sum(z.bit_count() for z in b)
        if any(z.bit_count()<2 for z in b):
            bad.append(b)
            continue
        good = tuple(i for i in range(0,r-1,2)
                     if len({(z>>i)&3 for z in b})==1 and ((b[0]>>i)&3) in [1,2])
        flip = sum(3<<i for i in good if b[0]&(1<<i))
        root = tuple(z^flip for z in b)
        orbits[h,len(good),root,good].append(b)
    result = []
    for key in sorted(orbits):
        h,g,root,good=key
        path = []
        for j in range(1<<g):
            gray=j^(j>>1)
            flip=sum(3<<i for t,i in enumerate(good) if gray&(1<<t))
            path.append(tuple(z^flip for z in root))
        assert set(path)==set(orbits[key])
        result.append(path)
    return sorted(bad,key=lambda b:sum(bool(z) for z in b)),result

def run(d,box,products):
    # Cell starts use disjoint intervals for the threshold case, and
    # axis-local intervals in the box case.
    products = [(m,O,*paths(m.bit_length()-1,d)) for m,O in products]
    P=sum(len(p) for m,O,bad,p in products)
    data_n=max(o+m for m,O,_,_ in products for o in O)
    a=1
    while (a**d if box else comb(a,d))<P:
        a+=1
    aux=range(data_n,data_n+a)
    connectors=list(product(aux,repeat=d) if box else combinations(aux,d))[:P]
    values={connectors[0]:F(1)}
    samples=[(tuple(frozenset([x]) for x in connectors[0]) if box
              else frozenset(connectors[0]), F(1))]
    stats=Counter()
    next_path=0
    data=set()
    for m,O,bad,pp in products:
        r=m.bit_length()-1
        X={}
        M=m**d
        olddata=list(data)
        def label(t):
            return tuple(x+o for x,o in zip(t,O))
        def sample(fs,con=None):
            parts=tuple(frozenset(o+i for i,t in enumerate(f) if t)
                        for f,o in zip(fs,O))
            if box:
                return parts if con is None else tuple(p|{x} for p,x in zip(parts,con))
            return frozenset.union(*parts) | (frozenset() if con is None else frozenset(con))

        def candidate(fs,pivot,con=None):
            # Compute actual expansions of the Boolean row; never substitute
            # the claimed Fourier expansion from the proof.
            S=sample(fs,con)
            A=F(0)
            if not box:
                A=sum((values[z] for z in olddata if all(x in S for x in z)),F(0))
            A*=M
            if A:
                stats["nonzero previous contribution"]+=1
            if con is not None and con in values:
                A+=M*values[con]
            B=int(pivot is None)*M
            for term in product(*(spectrum(f) for f in fs)):
                idx=tuple(e[0] for e in term)
                v=prod(e[1] for e in term)
                if idx==pivot:
                    B+=v
                else:
                    assert idx in X
                    A+=X[idx]*v
            assert B
            return -A/B,S

        def row(idx,res):
            value,S=res
            samples.append((S,F(0)))
            if idx is not None:
                assert idx not in X
                X[idx]=value
            return value

        for b in bad:
            row(b,candidate([pure(m,u) for u in b],b))
        for path in pp:
            z=connectors[next_path]
            b=path[0]
            fs=[pure(m,u) for u in b]
            choices=[candidate(fs,b,c) for c in [z,None]]
            value=row(b,max(choices,key=lambda p:abs(p[0])))
            if abs(choices[1][0])>abs(choices[0][0]):
                stats["omitted connector"]+=1
            assert abs(value)>=abs(values[z])*(1<<(d-1))
            for g in path[1:]:
                # Build actual binary indicators by flipping the sign
                # on each affine coset and optionally complementing.
                families=[]
                for u,v in zip(b,g):
                    assert u.bit_count()==v.bit_count() and (u^v).bit_count()==2
                    family=[]
                    for q in range(m):
                        for s in [1,-1]:
                            f=[]
                            for x in range(m):
                                inside=((x^q)&u&v)==0 and chi(u^v,x^q)==1
                                f.append(int(chi(u,x)*s*(-1 if inside else 1)==1))
                            family.append(tuple(f))
                    families.append(sorted(set(family)))
                target=abs(X[b])*prod((1<<(t.bit_count()-1))-1 for t in b)
                for fs in product(*families):
                    res=candidate(fs,g)
                    if abs(res[0])>=target:
                        row(g,res)
                        break
                else:
                    raise AssertionError("amplification failed")
                stats["steps"]+=1
                stats["strict gains"]+=int(target>abs(X[b]))
                b=g
            next_path+=1
            if next_path<P:
                nz=connectors[next_path]
                for signs in product([1,-1],repeat=d):
                    res=candidate([pure(m,t,s) for t,s in zip(b,signs)],None,nz)
                    if abs(res[0])*(1<<d)>=abs(X[b]):
                        values[nz]=row(None,res)
                        break
                else:
                    raise AssertionError("connector failed")
        assert len(X)==M
        raw=W(X[t] for t in product(range(m),repeat=d))
        for t,v in zip(product(range(m),repeat=d),raw):
            x=label(t)
            assert x not in values
            data.add(x)
            values[x]=v/M
    assert next_path==P
    assert len(samples)==len(values)==len(set(s for s,_ in samples))
    # Verify the original Boolean incidence equations in physical coordinates,
    # including a search for interference from *future* products/connectors.
    # Inactive singleton/own-support samples add an identity or triangular block.
    for S,rhs in samples:
        labels=product(*S) if box else combinations(sorted(S),d)
        assert sum((values.get(t,0) for t in labels),F(0))==rhs
    mx=max(abs(values[u]) for u in data)
    assert mx and mx.denominator & (mx.denominator-1)==0
    print("box" if box else "threshold",d,"data",len(data),"connectors",P,
          "aux",a,"active rows",len(samples),"floor log2 data witness",
          mx.numerator.bit_length()-mx.denominator.bit_length(),dict(stats))

if __name__=="__main__":
    run(2,False,[(8,(0,8)),(8,(16,24)),(16,(0,16))])
    run(2,True,[(32,(0,0))])
    run(3,True,[(16,(0,0,0))])
