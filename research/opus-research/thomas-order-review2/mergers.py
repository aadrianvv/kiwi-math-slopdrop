#!/usr/bin/env python3
"""How many of the 19 groups on Q x {0,1} preserving the matching (oriented fibres) are separated by the data visible on 4-tuples (or
3-tuples) of points of Q x Q?  Runs small_reducts.py for Qx2, arity 4, and restricts its systems.  Usage: mergers.py"""
import sys, io, os, contextlib
sys.argv=["small_reducts.py","Qx2","4"]
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"small_reducts.py")).read(); g={}
with contextlib.redirect_stdout(io.StringIO()): exec(compile(src,"small_reducts.py","exec"),g)
types,al,rel,m=g["types"],g["allp_"],g["rel"],g["m"]
S=[p for p in al if all(m(types[i])==m(types[j]) for i,j in rel(p))]
def rk(v): s=sorted(set(v)); return tuple(s.index(x) for x in v)
def restrict(p,o,k):                     # o oriented fibres and k further base points: identifications between reduced types
    red=[(tuple(t[i][0] for i in range(o)),rk([t[i][1] for i in range(o+k)])) for t in types]; par={r:r for r in red}
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for i,j in rel(p):
        a,b=f(red[i]),f(red[j])
        if a!=b: par[max(a,b)]=min(a,b)
    return tuple(sorted((r,f(r)) for r in par))
def count(shapes): return len({tuple(restrict(p,o,k) for o,k in shapes) for p in S})
for n in (3,4):
    lin=[(o,n-2*o) for o in range(n//2+1)]; cir=[(o,n-3*o) for o in range(n//3+1)]
    print(f"arity {n}: {len(S)} groups; separated: linear fibres {count(lin)}, circular fibres {count(cir)}")
