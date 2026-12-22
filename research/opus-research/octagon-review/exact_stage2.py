#!/usr/bin/env python3
"""Stage 2: exact treatment over Q(sqrt2) of the assignments listed by lines_modp.cpp, and exact Jordan check.
usage: exact_stage2.py POLYGON SURVIVORS      (own arithmetic: class of a+b sqrt2 with Fractions; nothing from ../octagon)"""
import sys
from fractions import Fraction as F
from math import isqrt
from collections import Counter
class Q:
    __slots__=('a','b')
    def __init__(s,a,b=0): s.a=a; s.b=b
    def __add__(s,o): return Q(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Q(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Q(s.a*o.a+2*s.b*o.b,s.a*o.b+s.b*o.a)
    def __neg__(s): return Q(-s.a,-s.b)
    def inv(s): n=F(s.a*s.a-2*s.b*s.b); return Q(s.a/n,-s.b/n)
    def zero(s): return s.a==0 and s.b==0
    def sign(s):
        """sign of a+b sqrt2 : clear denominators, then compare the integer a with -b sqrt2 through isqrt"""
        a,b=F(s.a),F(s.b); n=a.denominator*b.denominator; a=int(a*n); b=int(b*n)
        if b==0: return (a>0)-(a<0)
        fl=isqrt(2*b*b); lo,hi=(fl,fl+1) if b>0 else (-fl-1,-fl)      # lo < b sqrt2 < hi strictly
        return 1 if a+lo>=0 else -1 if a+hi<=0 else None
    def __eq__(s,o): return s.a==o.a and s.b==o.b
    def __hash__(s): return hash((s.a,s.b))
    def __float__(s): return float(s.a)+float(s.b)*2**.5
O,I,T=Q(0),Q(1),Q(0,1)
toks=open(sys.argv[1]).read().split(); m=int(toks[0]); z=list(map(int,toks[1:])); h=m//2
V=[(Q(z[4*i],z[4*i+1]),Q(z[4*i+2],z[4*i+3])) for i in range(m)]
cr=lambda a,b,c:(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def onseg(p,a,b):
    if not cr(a,b,p).zero(): return False
    d=(p[0]-a[0])*(p[0]-b[0])+(p[1]-a[1])*(p[1]-b[1]); return d.sign()<=0      # (p-a).(p-b) <= 0
E=[(V[i],V[(i+1)%m]) for i in range(m)]
# Jordan: vertices distinct; for each pair of edges solve for the meeting set by orientations + on-segment tests
assert len(set(V))==m and all(V[i+h]==(-V[i][0],-V[i][1]) for i in range(h))
for i in range(m):
    for j in range(i+1,m):
        (a,b),(c,d)=E[i],E[j]; s=[cr(a,b,c).sign(),cr(a,b,d).sign(),cr(c,d,a).sign(),cr(c,d,b).sign()]
        proper=s[0]*s[1]<0 and s[2]*s[3]<0; touch={p for p in (c,d) if onseg(p,a,b)}|{p for p in (a,b) if onseg(p,c,d)}
        shared={a,b}&{c,d}; assert not proper and touch==shared and len(shared)==(1 if (j-i) in (1,m-1) else 0),(i,j)
print("Jordan and centrally symmetric: OK (all",m*(m-1)//2,"pairs of edges)")
ax=set()
for a,b in E:
    if a[1].zero() and b[1].zero(): print("edge on x-axis!")
    elif a[1].sign()*b[1].sign()<=0: ax.add(a[0]-a[1]*(b[0]-a[0])*(b[1]-a[1]).inv())
print("J meets the x-axis in",len(ax),"points:",sorted((round(float(x),6),f"{x.a}{x.b:+}r2") for x in ax))
L=[(a[0]*b[1]-a[1]*b[0],a[1]-b[1],b[0]-a[0]) for a,b in E]
C=[(T,O),(I,I),(O,T),(-I,I),(-T,O),(-I,-I),(O,-T),(I,-I)]
def row(k,f): l,(c,s)=L[f],C[k]; return [l[0],l[1],l[2],l[1]*c,l[2]*c,l[1]*s,l[2]*s]
ROW=[[row(k,f) for f in range(m)] for k in range(8)]
def kernel(f):
    M=[ROW[k][f[k]][:] for k in range(8)]; piv=[]; r=0
    for c in range(7):
        p=next((i for i in range(r,8) if not M[i][c].zero()),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; q=M[r][c].inv(); M[r]=[x*q if not x.zero() else x for x in M[r]]
        for i in range(8):
            if i!=r and not M[i][c].zero(): g=M[i][c]; M[i]=[x if y.zero() else x-g*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    out=[]
    for c in range(7):
        if c in piv: continue
        v=[O]*7; v[c]=I
        for i,pc in enumerate(piv): v[pc]=-M[i][c]
        out.append(v)
    return out
A=[tuple(map(int,l.split()))[:8] for l in open(sys.argv[2])]; SA=set(A); cnt=Counter()
def orbit(f):
    for g in (f,tuple((x+h)%m for x in f)):
        for r in range(8):
            u=g[r:]+g[:r]; yield u; yield u[::-1]
gen=set(); flat=set(); near=[]
while SA:
    f=next(iter(SA)); o=set(orbit(f)); assert o<=SA; SA-=o; w=len(o); cnt['orbits']+=1    # list is closed under the group
    K=kernel(f)
    if len(K)!=1: cnt['exact kernel dim %d'%len(K)]+=w; continue
    X=K[0]
    if X[0].zero(): cnt['t=0 (no affine solution)']+=w; continue
    q=X[0].inv(); X=[x*q for x in X]; area=X[3]*X[6]-X[4]*X[5]
    P=[(X[1]+c*X[3]+s*X[5],X[2]+c*X[4]+s*X[6]) for c,s in C]
    bad=sum(not onseg(P[k],*E[f[k]]) for k in range(8)); g='flat' if area.zero() else 'GENUINE'
    cnt[g+(' on J' if bad==0 else ' on the lines, not on the edges')]+=w
    if bad==0: (flat if g=='flat' else gen).update([frozenset(P)]+([frozenset((-x,-y) for x,y in P)]))
for k in sorted(cnt): print("  ",k,":",cnt[k])
print("point sets: flat on J",dict(Counter(map(len,flat)))," genuine on J",len(gen))
for s in flat:
    if len(s)==8: print("   eight-point flat set:",sorted((round(float(x),6),round(float(y),6)) for x,y in s))
for s in gen: print("   octagon:",sorted((round(float(x),4),round(float(y),4)) for x,y in s))
