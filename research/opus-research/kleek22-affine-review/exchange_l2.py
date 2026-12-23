#!/usr/bin/env python3
"""Lemma 7: a configuration over Q(t) (n=3) in which ALL pivots x in B are infinite and the shortest directed cycle has
length l=2 (random near-degenerate tuples gave only l=1).  y1,y1' ~ x2 and y2,y2' ~ x1.  Then full lemma7() on B+C."""
import sys, random; sys.dont_write_bytecode=True
import nonarch_charts as A
from collections import Counter
F=A.F; t=A.T; O=F(0); I=F(1); A.rng=random.Random(1); A.cnt=Counter()
s=t; r=t*t
K=[[O,1-s,O,s],[-r,1-s,r,s],[1-s,O,s,O],[1-s,-r,s,r]]          # rows y1,y1',y2,y2' in the basis x1..x4 (row sums 1)
K=[[A.c(x) for x in q] for q in K]
E=[[F(int(i==j)) for i in range(4)] for j in range(4)]
be=A.solve(K,E); print("orders of max|beta_x| (negative = infinite):",[A.maxabs(b).val() for b in be])
out={}
for i in range(4):
    m=A.maxabs(be[i]); out["x",i]=[("y",j) for j in range(4) if (be[i][j]/m).std()!=0]; out["y",i]=[("x",j) for j in range(4) if K[i][j].std()!=0]
cy=A.shortest_cycle(out); print("shortest cycle:",cy)
J=[i for z,i in cy if z=="x"]; Y=[i for z,i in cy if z=="y"]
print("det kappa[I,J] unit:",A.det([[K[j][i] for i in J] for j in Y]).unit()," det beta[J,I] order:",A.det([[be[i][j] for j in Y] for i in J]).val())
X=[[F(A.fmpq(a,2)) for a in v] for v in ((1,0,0),(0,1,0),(0,0,1),(-1,-1,-1))]; HB=[[I]+x for x in X]
HC=[[sum((K[j][i]*HB[i][l] for i in range(4)),O) for l in range(4)] for j in range(4)]
B,C,fin=A.lemma7(HB+HC,range(8)); print("Lemma 7 on the 8 points: B =",B,"C =",C,"finite pivots:",[p[0] for p in fin],dict(A.cnt))
