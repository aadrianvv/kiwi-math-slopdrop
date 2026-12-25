"""Exact (rational) checks in the plane of the examples and of the inequality eta <= dist <= 4 eta (d=2). Illustration only.
Depth of x for a finite measure: min over closed half-planes with x on the boundary; exact via perturbed critical directions."""
from fractions import Fraction as Fr
import random, itertools
def depth(x,pts):
    at=sum(w for (p,w) in pts if p==x); v=[((p[0]-x[0],p[1]-x[1]),w) for p,w in pts if p!=x]
    if not v: return at
    best=None
    dirs=[]
    for (a,b),_ in v: dirs+=[(-b,a),(b,-a)]
    dirs+=[(1,0)]
    for n in dirs:                       # minimum is reached next to a critical normal n, i.e. at n +- tiny rotation
        for s in (1,-1):
            r=(-s*n[1],s*n[0]); m=at
            for (a,b),w in v:
                k=a*n[0]+b*n[1]
                if k>0 or (k==0 and a*r[0]+b*r[1]>0): m+=w
            best=m if best is None else min(best,m)
    return best
def cands(P):                            # Pi is attained at a point, or at an intersection of two lines through points
    L=list(itertools.combinations(P,2)); c=set(P)
    for (a,b),(p,q) in itertools.combinations(L,2):
        d1=(b[0]-a[0],b[1]-a[1]); d2=(q[0]-p[0],q[1]-p[1]); D=d1[0]*d2[1]-d1[1]*d2[0]
        if D: t=Fr((p[0]-a[0])*d2[1]-(p[1]-a[1])*d2[0],1)/D; c.add((a[0]+t*d1[0],a[1]+t*d1[1]))
    c=list(c); cen=(sum(x for x,_ in P)/Fr(len(P)),sum(y for _,y in P)/Fr(len(P)))
    return c+[cen]
F=lambda x,y:(Fr(x),Fr(y))
V=[F(0,0),F(6,0),F(0,6)]
# (1) weights 1/3+e,1/3+e,1/3-2e on the vertices: Pi = max weight
for e in (Fr(1,100),Fr(1,10)):
    P=list(zip(V,(Fr(1,3)+e,Fr(1,3)+e,Fr(1,3)-2*e))); C=cands(V)+[F(2,2),F(1,3),F(3,3),F(1,0)]
    print("(1) e=%s: Pi=%s, expected %s"%(e,max(depth(x,P) for x in C),Fr(1,3)+e))
# (2) small atom at y: y is the only deepest point
for y in (F(1,1),F(2,3),F(4,1)):
    e=Fr(1,50); P=[(v,(1-e)/3) for v in V]+[(y,e)]; D={x:depth(x,P) for x in cands(V+[y])}; M=max(D.values())
    print("(2) y=(%s,%s): Pi=%s expected %s, deepest: %s"%(y[0],y[1],M,(1-e)/3+e,[tuple(map(str,x)) for x in D if D[x]==M]))
# (3) equal mass spread arbitrarily inside three vertex regions: still Pi=1/3
random.seed(1)
Q=[F(-random.randint(0,9),-random.randint(0,9)) for _ in range(3)]+[F(20+random.randint(0,9),-random.randint(0,5)) for _ in range(3)]+[F(-random.randint(0,5),20+random.randint(0,9)) for _ in range(3)]
P=[(q,Fr(1,9)) for q in Q]; print("(3) nine points in three clusters: Pi =",max(depth(x,P) for x in cands(sorted(set(Q)))))
# (4) random weights near 1/3 in fixed regions plus stray points in the middle: Pi-1/3 vs the distance bound of the proof for the fixed cover
bad=0; worst=0
for _ in range(200):
    pts=[F(-1,-2),F(-3,-1),F(9,-1),F(11,-2),F(-1,9),F(-2,12)]; w=[Fr(random.randint(30,36)) for _ in pts]
    st=[F(random.randint(1,3),random.randint(1,4))]; w+=[Fr(random.randint(0,6))]
    tot=sum(w); P=[(p,x/tot) for p,x in zip(pts+st,w)]
    eta=max(depth(x,P) for x in cands(sorted(set(pts+st))))-Fr(1,3)
    # upper bound for dist(P, minimisers): put the stray atom into one of the three clusters (allowed: the stray point satisfies x+y<8, so no line meets all three groups)
    q=[P[0][1]+P[1][1],P[2][1]+P[3][1],P[4][1]+P[5][1]]; s=P[6][1]
    up=min(sum(max(a-Fr(1,3),0) for a in [q[j]+(s if j==i else 0) for j in range(3)]) for i in range(3))
    ok=(0<=eta<=up<=4*eta); bad+=not ok; worst=max(worst,up/eta if eta else 0)
    if not ok: print("    case:",[str(x) for x in q],"stray",st[0],str(s),"eta",eta,"up",up)
print("(4) 200 random cases: eta <= upper bound <= 4 eta violated in",bad,"cases; largest ratio %.3f"%float(worst))
