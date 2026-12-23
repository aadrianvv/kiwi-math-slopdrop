#!/usr/bin/env python3
"""Upper bounds for the number of closed supergroups of explicit groups G0 (all interpretable in (N;=)).
An orbit system (E_2..E_L) of a supergroup is a family of equivalence relations on G0-orbits of tuples of DISTINCT points that is
invariant under coordinate permutations, compatible with restriction, and has the extension property (1.1 of PROOF.md).
We enumerate with SAT all E_2,..,E_L with these properties and print the number of different (E_2..E_j) that survive.
Usage: count_reducts.py L [substring of the case name]   (needs python-sat; L=4 takes minutes)
This is an upper bound for the number of different j-ary orbit systems of closed supergroups."""
import itertools, sys
from pysat.solvers import Cadical153, Minisat22
def orbits(points,canon,L):
    """points: finite window; canon(tuple)->canonical form"""
    O=[]
    for k in range(1,L+1):
        seen={}
        base=[()] if k==1 else [r for r in O[-1]]
        for b in base:
            for p in points:
                if p in b: continue
                c=canon(b+(p,)); seen.setdefault(c,c)
        O.append(list(seen))
    return O
def solve(name,points,canon,L,limit=None):
    if len(sys.argv)>2 and sys.argv[2] not in name: return
    limit=limit or (5000 if L<=3 else 300)          # a printed value equal to the limit means "at least"
    O=orbits(points,canon,L); ind=[{o:i for i,o in enumerate(x)} for x in O]
    cnt=itertools.count(1); var={}
    def v(k,i,j):
        if i==j: return None
        a=(k,min(i,j),max(i,j))
        if a not in var: var[a]=next(cnt)
        return var[a]
    cl=[]
    for k in range(1,L+1):
        n=len(O[k-1])
        for i,j,l in itertools.combinations(range(n),3):
            a,b,c=v(k,i,j),v(k,j,l),v(k,i,l); cl+= [[-a,-b,c],[-a,-c,b],[-b,-c,a]]
        for i in range(n):
            for j in range(i): v(k,i,j)
        # coordinate permutations (generators)
        gens=[tuple([1,0]+list(range(2,k))),tuple(list(range(1,k))+[0])] if k>1 else []
        for g in gens:
            m=[ind[k-1][canon(tuple(o[x] for x in g))] for o in O[k-1]]
            for i in range(n):
                for j in range(i):
                    a,b=v(k,i,j),v(k,m[i],m[j]); cl+=[[-a,b],[a,-b]]
        if k>1:
            r=[ind[k-2][canon(o[:-1])] for o in O[k-1]]
            ov={}
            for i,x in enumerate(r): ov.setdefault(x,[]).append(i)
            for i in range(n):
                for j in range(i):
                    if r[i]!=r[j]: cl.append([-v(k,i,j),v(k-1,r[i],r[j])])
            for i in range(n):
                for y in range(len(O[k-2])):
                    if y!=r[i]: cl.append([-v(k-1,r[i],y)]+[v(k,i,j) for j in ov[y]])
    out=[]
    for J in range(2,L+1):
        pv=[x for (k,i,j),x in var.items() if k<=J]
        with Cadical153(bootstrap_with=cl) as s0: pass
        s=Minisat22(bootstrap_with=cl); c=0
        while s.solve():
            mod=set(x for x in s.get_model() if x>0); c+=1
            s.add_clause([-x if x in mod else x for x in pv])
            if c>=limit: break
        out.append(c); s.delete()
    print("%-46s orbits on distinct k-tuples %s; surviving systems, by arity 2..%d: %s"%(name,[len(x) for x in O],L,out),flush=True)
def relabel(seq):
    d={}; return tuple(d.setdefault(x,len(d)) for x in seq)
R=range
def c_prod(t): return tuple(zip(relabel([a for a,b in t]),relabel([b for a,b in t])))
def c_prod2(t): return min(c_prod(t),c_prod([(b,a) for a,b in t]))
def c_wr(t):   # rows permuted, each row its own symmetric group: Sym wr Sym
    rows=relabel([a for a,b in t]); d={}; out=[]
    for r,(a,b) in zip(rows,t): e=d.setdefault(r,{}); out.append((r,e.setdefault(b,len(e))))
    return tuple(out)
def c_diag(t): return tuple(zip(relabel([a for a,b in t]),[b for a,b in t]))
def c_diagZ2(t): return min(c_diag(t),c_diag([(a,1-b) for a,b in t]))
def c_pairs(t):  # ordered pairs of distinct points
    f=relabel([x for p in t for x in p]); return tuple((f[2*i],f[2*i+1]) for i in range(len(t)))
def c_edges(t):
    best=None
    for fl in itertools.product((0,1),repeat=len(t)):
        f=relabel([x for p,s in zip(t,fl) for x in (p if s==0 else p[::-1])])
        c=tuple(tuple(sorted((f[2*i],f[2*i+1]))) for i in range(len(t)))
        if best is None or c<best: best=c
    return best
L=int(sys.argv[1]) if len(sys.argv)>1 else 3
n=2*L
if __name__=="__main__":
    solve("Sym(N) on N x {0,1} (diagonal)",list(itertools.product(R(L+1),R(2))),c_diag,L)
    solve("Sym(N) x Z2 on N x {0,1}",list(itertools.product(R(L+1),R(2))),c_diagZ2,L)
    solve("Sym(N) x Sym(N) on N^2",list(itertools.product(R(L+1),R(L+1))),c_prod,L)
    solve("(Sym(N) x Sym(N)):2 on N^2 (rook graph)",list(itertools.product(R(L+1),R(L+1))),c_prod2,L)
    solve("Sym wr Sym on N^2 (equivalence relation)",list(itertools.product(R(L+1),R(L+1))),c_wr,L)
    solve("Sym(N) on 2-subsets (Johnson graph)",list(itertools.combinations(R(n),2)),c_edges,L)
    if L<=3: solve("Sym(N) on ordered pairs",[p for p in itertools.product(R(n),R(n)) if p[0]!=p[1]],c_pairs,L)
