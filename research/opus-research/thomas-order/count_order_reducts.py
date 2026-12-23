#!/usr/bin/env python3
"""Upper bounds for the number of closed supergroups of explicit groups interpretable in (Q;<), through orbit systems on
tuples of distinct points (same SAT method as ../thomas-review2/count_reducts.py, whose functions are imported).
Usage: count_order_reducts.py L LIMIT [substring]   (needs python-sat). A printed value equal to LIMIT means 'at least'."""
import sys, os, itertools
L=int(sys.argv[1]); LIM=int(sys.argv[2]); sub=sys.argv[3] if len(sys.argv)>3 else ""
sys.argv=[sys.argv[0],str(L)]
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","thomas-review2"))
import count_reducts as C
def rk(xs):
    s=sorted(set(xs)); return [s.index(x) for x in xs]
def c_q(t): return tuple(rk(t))
def c_qa(t):          # Q with the point 100 named; canonical representative keeps the side of 100
    lo=sorted(x for x in set(t) if x<100); hi=sorted(x for x in set(t) if x>100)
    return tuple(100 if x==100 else (100-len(lo)+lo.index(x) if x<100 else 101+hi.index(x)) for x in t)
def c_2(t): return tuple(zip(rk([a for a,b in t]),[b for a,b in t]))        # Q x {0,1}, diagonal action, copies named
def c_lex(t):         # [Q]^2-like: Q wr Q acting on Q x Q lexicographically (each block its own order)
    rows=rk([a for a,b in t]); out=[]
    for r,(a,b) in zip(rows,t):
        bs=sorted(set(y for x,y in t if x==a)); out.append((r,bs.index(b)))
    return tuple(out)
H=[x/2 for x in range(-2,2*L+1)]          # window: also points below and between the canonical representatives 0..L-1
cases=[("Q",H,c_q),
 ("(Q,a): one named point",[100+x/2 for x in range(-2*L-1,2*L+2)],c_qa),
 ("Q x {0,1} diagonal",list(itertools.product(H,range(2))),c_2),
 ("Aut(Q) wr Aut(Q) on Q x Q",list(itertools.product(H,H)),c_lex)]
if __name__=="__main__":
    for name,pts,can in cases:
        if sub in name: C.solve(name,pts,can,L,limit=LIM)
