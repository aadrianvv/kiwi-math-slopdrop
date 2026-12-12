"""Supplementary exact checks for matching.md. Python 3 and SymPy."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random
import sympy as sp

rng = Random(37)

def check_turan():
    x = sp.Symbol("x")
    p = [None, sp.Integer(1)]
    for m in range(2, 20):
        p.append(sp.expand((m*x*p[-1] - (x*x+4)*sp.diff(p[-1],x))/2))
        if m < 3:
            continue
        gap = sp.Poly(p[m-1]**2 - p[m]*p[m-2] - (m-1)*p[m-2]**2, x)
        if gap.is_zero:
            assert m==3
            continue
        assert gap.LC() > 0
        assert all(multiplicity%2==0 for _,multiplicity in gap.intervals())
    print("17 exact Turan inequalities, m=3 to 19")

def sign_product(seq):
    return sum(a for a in seq if a>0)*sum(-a for a in seq if a<0)

def check_step():
    total=0
    values = [Q(t,2) for t in range(-3,4)]
    for m in (3,4,5):
        for a in product(values,repeat=m):
            if sign_product(a)>1:
                continue
            for g in (Q(0),Q(1,3),Q(1),Q(13,5),Q(7)):
                d=sum(a)-g
                e=(m-1)+g*d
                if e:
                    assert sign_product([d-b for b in a])<=e*e
                    total+=1
    print(total,"rational transfer cases")

def check_words():
    # Orders respecting comparisons at all gaps. Enumerate without formula (2).
    checked=0
    for sizes in ((2,3,2),(3,3,3),(2,3,3,2)):
        levels=[]
        start=0
        for n in sizes:
            levels.append(list(range(start,start+n)))
            start+=n
        for attempt in range(14):
            gaps={}
            for left,right in zip(levels,levels[1:]):
                k=min(len(left),len(right))
                if attempt:
                    k=rng.randrange(1,k+1)
                for i,j in zip(rng.sample(left,k),rng.sample(right,k)):
                    gaps[i,j]=Q(rng.randrange(0,5),4)
            before={u:{v for sl in levels[:i] for v in sl if (v,u) not in gaps}
                    for i,lev in enumerate(levels) for u in lev}
            actual=Counter()
            def walk(word,remain):
                if not remain:
                    weight=Q(1)
                    for (i,j),val in gaps.items():
                        if word.index(i)>word.index(j):
                            weight*=val
                    actual[sum(i>j for i,j in zip(word,word[1:]))]+=weight
                    return
                for u in remain:
                    if not (before[u]&remain):
                        walk(word+[u],remain-{u})
            walk([],set(before))
            # Compare to all admissible gap choices and Eulerian factors.
            poly=Counter()
            for k in range(len(sizes)):
                for subset in combinations(gaps,k):
                    endpoints={v for edge in subset for v in edge}
                    if len(endpoints)<2*k:
                        continue
                    if any(sum(u in lev for u,v in subset)>1 for lev in levels):
                        continue
                    weight=Q(1)
                    for edge in subset:
                        weight*=gaps[edge]
                    free=[list(permutations(set(lev)-endpoints)) for lev in levels]
                    for words in product(*free):
                        poly[k+sum(i>j for word in words for i,j in zip(word,word[1:]))]+=weight
            assert poly==actual
            checked+=1
    print(checked,"weighted comparisons with direct linear-extension enumeration")

if __name__=="__main__":
    check_turan()
    check_step()
    check_words()
