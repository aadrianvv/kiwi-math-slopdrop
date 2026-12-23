"""Referee's exact checks (rational arithmetic, no floats). Code written from the definitions in PROOF.md Section 1,
not from verify.py.  Unit vectors are rational (inverse stereographic projection)."""
from fractions import Fraction as F
import random
random.seed(20261)
eps,c,eta=F(1,100),F(4,5),F(1,10)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def unit(k):
    t=[F(random.randint(-9,9),random.randint(1,9)) for _ in range(k-1)]; n=dot(t,t)
    v=[2*x/(1+n) for x in t]+[(1-n)/(1+n)]; random.shuffle(v); return v
def ball(k=3):
    return [F(random.randint(0,10),10)*x for x in unit(k)]
def Pi(u,a): d=dot(u,a); return [x-d*y for x,y in zip(a,u)]
def rho(u,s): q=Pi(u,s); return 1-eps*dot(q,q)
def w(u,s):
    su=dot(s,u); f=1-eps*dot(s,s)-eps*su*su
    return [f*x+2*eps*su*y for x,y in zip(u,s)]
def kap(u,s): return c*(s[0]**2-s[1]**2+(u[0]**2-u[1]**2)*(1-dot(s,s)))
def yact(u,z,s,a):
    p=Pi(u,a); k=kap(u,s); v=[-k*x for x in p]+[eta*x for x in p]; zv=dot(z,v); wa=dot(w(u,s),a)
    return [wa*zi+vi-zv*zi for zi,vi in zip(z,v)]
E3=[[F(int(i==j)) for i in range(3)] for j in range(3)]
def ymat(u,z,s):           # list of 6 rows
    cols=[yact(u,z,s,e) for e in E3]; return [[cols[j][i] for j in range(3)] for i in range(6)]
def act(M,a): return [dot(r,a) for r in M]
def chord_end(s,u):        # rational second endpoint for |s|=1
    d=dot(s,u); return [x-2*d*y for x,y in zip(s,u)]
N=400
for _ in range(N):
    u,z=unit(3),unit(6); s=unit(3); t=chord_end(s,u); l=F(random.randint(0,20),20)
    m=[(1-l)*x+l*y for x,y in zip(s,t)]
    A,B,C=ymat(u,z,s),ymat(u,z,t),ymat(u,z,m)
    assert all(C[i][j]==(1-l)*A[i][j]+l*B[i][j] for i in range(6) for j in range(3))   # (1.2) affine on chords
    assert rho(u,s)==rho(u,t)==rho(u,m)
    assert abs(kap(u,m))<=c
    assert act(C,u)==[rho(u,m)*x for x in z]                                          # y u = rho zeta
    assert ymat([-x for x in u],[-x for x in z],m)==C
    d=[x-y for x,y in zip(t,s)]
    assert act(A,d)==act(B,d)                                                         # the two ends see each other
    a=unit(3); assert dot(z,act(C,a))==dot(w(u,m),a)                                  # zeta.y a = w.a
    # Lemma 1, exact inequality at random rational points
    u2,z2=unit(3),unit(6); gap=rho(u2,m)-dot(z2,act(C,u2)); assert gap>0 or (u2,z2) in ((u,z),([-x for x in u],[-x for x in z]))
    # deviation |w-u|<=4eps, trace formula at +-e_i
    dev=[x-y for x,y in zip(w(u,m),u)]; assert dot(dev,dev)<=(4*eps)**2
    for i,sg in ((0,1),(0,-1),(1,1),(1,-1)):
        v=[sg*x for x in E3[i]]; Y=ymat(u,z,v); tr=Y[0][0]+Y[1][1]+Y[2][2]; k=kap(u,v); assert k==(c if i==0 else -c)
        x=dot(u,z[:3]); assert tr==dot(w(u,v),z[:3])-2*k+k*(dot(z[:3],z[:3])-x*x)-eta*dot(z[3:],Pi(u,z[:3]))
        assert tr<0 if i==0 else tr>0
    # (1.1): defect of the segment is lam(1-lam)(b'-b)(s'-s)
    s1,s2=ball(),ball(); b1,b2=ymat(unit(3),unit(6),s1),ymat(unit(3),unit(6),s2)
    ms=[(1-l)*x+l*y for x,y in zip(s1,s2)]; mb=[[(1-l)*x+l*y for x,y in zip(r1,r2)] for r1,r2 in zip(b1,b2)]
    third=[(1-l)*x+l*y for x,y in zip(act(b1,s1),act(b2,s2))]; ds=[y-x for x,y in zip(s1,s2)]; db=[[y-x for x,y in zip(r1,r2)] for r1,r2 in zip(b1,b2)]
    assert [x-y for x,y in zip(third,act(mb,ms))]==[l*(1-l)*x for x in act(db,ds)]
assert c*c+eta*eta<(1-3*eps)**2
assert F(1,4)/c-c+eta/2+4*eps<0
print("exact checks OK on",N,"random rational configurations; trace bound",F(1,4)/c-c+eta/2+4*eps)
