#!/usr/bin/env python3
"""Sanity check for the quartic finite-tools group (entry P3g).  Standard library only.

Complements the root scripts verify_fillers.py and verify_finite_quartics.py:
 1. 06-protected-site-obstruction.md: R_E(7)=8 for E={1,3,5,10,13}, its involved sources.
 2. mixed-sign-quartic-shared-parameter-58-64.md: counts 20/44 at 58/64, cleanliness at 64
    and unchanged protected fibres for U = 211 (the smallest allowed), 212, 500, 997, 1000, 5000
    (the root script uses U = 1000 only).
 3. mixed-sign-quartic-dyadic-clean-reservoir.md: F_m has the stated shape, even values below
    D_m, (F_m*F_m)(h) <= 48 for all h and m <= 16, equality at h = 40 for m >= 5.
 4. mixed-sign-quartic-first-shadow-and-in-band-repair.md: for n=5, U=1, T=200, R(n)=8,
    R(n+B)=6 (dirty), nothing in between; adding P_3, Y_5 gives 8 and 12 with n+B clean.
 5. mixed-sign-quartic-universal-clean-lift.md: for (2,2,-3,-3), E={1,2,4,7}, A0={3,5,6}, the
    identity R_{A0 u V}(n) = R_{A0}(n) + 4 R_E(n) on |n| <= 40 and preservation of cleanliness.
SANITY-ONLY (finite instances of statements proved in general).
"""
from collections import Counter
import itertools
def G(S,a=2,b=3): return Counter(a*x-b*y for x in S for y in S)
def R(g,n): return sum(c*g[n-t] for t,c in g.items())
def clean(g,n): return all(not(t>0 and g[n-t] and c%2) for t,c in g.items())
ok=True
def chk(c,m):
    global ok
    if not c: ok=False; print('FAIL',m)
# 1. 06 protected site
E={1,3,5,10,13}; g=G(E)
chk(R(g,7)==8,'R_E(7)'); chk(g[17]==2 and g[-10]==1 and g[11]==2 and g[-4]==1,'pairs at 7'); chk(g[-4]==1,'g(-4)')
chk(sorted(t for t in g if g[t] and g[7-t])==[-10,-4,11,17],'involved at 7')
# 2. 58/64 at the smallest allowed U=211 and a few others
menus={1:[0,4],3:[0,6],5:[0,2],9:[0],16:[0,15],22:[0,12,15],25:[0,6,18]}
old=G(menus)
for U in (211,212,500,997,1000,5000):
    new=G([x+t*U for x,T in menus.items() for t in T])
    chk([R(new,n) for n in (58,64)]==[20,44],('5864',U))
    chk(clean(new,64),('clean64',U))
    chk(all(new[t]==old[t] for t in old if old[t] and old[58-t]),('protected fibers',U))
# 3. dyadic: F_m*F_m <= 48 for m<=16, =48 at h=40 for m>=5; F_infinity bound
for m in range(1,17):
    P=[2**i-1 for i in range(m+1)]; Q=[0]+[2**i for i in range(m+1)]
    F=Counter(i+j for i in P for j in Q)
    chk(max(F.values())<=2,'F<=2')
    D=2**(m+1)-1
    chk(F[0]==1 and F[D]==1 and all(v==2 for k,v in F.items() if k not in (0,D)),('F shape',m))
    FF=Counter()
    for i,fi in F.items():
        for j,fj in F.items(): FF[i+j]+=fi*fj
    chk(max(FF.values())<=48,('48',m))
    if m>=5: chk(FF[40]==48,('h40',m))
    # clean horizon: bands 1<=h<D have only even F at positive indices j<=h
    chk(all(F[j]%2==0 for j in range(1,D) if F[j]),('even below D',m))
# 4. first shadow block, numerical
n,U,H,T=5,1,16,200; B=6*U
P=[3*(T+H+i)*U+n for i in (0,1)]; Y=[2*(T+j)*U for j in (0,1,2)]; Z=2*(T+2*H)*U+n
E=P+Y+[Z]; g=G(E)
chk(R(g,n)==8 and R(g,n+B)==6,'first shadow counts')
chk(all(R(g,m)==0 for m in range(n+1,n+B)),'empty between')
chk(not clean(g,n+B),'n+B dirty')
E2=E+[3*(T+H+3)*U+n, 2*(T+5)*U]; g2=G(E2)
chk(R(g2,n)==8 and R(g2,n+B)==12 and clean(g2,n+B),'P3,Y5 repair')
chk(all(R(g2,m)==0 for m in range(n+1,n+B)),'empty between 2')
# 5. universal clean lift, r=2, (2,2,-3,-3): R_{A0 u V}(n) = R_{A0}(n) + 4 R_E(n) on a window
a,b,r=2,3,2
E0={1,2,4,7}; A0={3,5,6}; K=40; L=10**4; W=10**9
V=set()
for e in E0:
    for s in (0,r): V.add(b*W+e+b*L*s)
    for t in (1-r,1): V.add(a*W+e+a*L*t)
chk(len(V)==4*len(E0) and min(V)>max(A0),'lift distinct')
gA=G(A0); gV=G(A0|V); gE=G(E0)
chk(all(R(gV,m)==R(gA,m)+2*r*R(gE,m) for m in range(-K,K+1)),'lift identity')
# cleanliness on fresh: every positive source with complement at m in window that is fresh has even count
for m in range(1,K+1):
    if R(gE,m) and clean(gA,m): chk(clean(gV,m),('lift clean',m))
print('06 protected site, 58/64 at U in {211,...,5000}, dyadic m<=16, first-shadow block, universal lift: checked')
print('ALL PASS' if ok else 'FAILURES')
raise SystemExit(0 if ok else 1)
