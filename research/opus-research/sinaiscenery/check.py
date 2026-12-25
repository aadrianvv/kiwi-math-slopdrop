"""Floating-point sanity checks (exploration only; the proof does not use them).
Survival p(h) of a killed walk (killed below 0, and with probability D(u) at height u) against 1/g(h), g''=(2/sigma^2) D g, g(0)=0, g'(0)=1.
Walk 1: steps +-1 (sigma^2=1).  Walk 2: steps -1 w.p. 2/3, +2 w.p. 1/3 (sigma^2=2, third moment nonzero).
f = unnormalised solution of f(x)=(1-D(x)) E f(x+step), f=0 below 0; p(h) is of order f(0)/f(h)."""
import math
def D(u,c): return min(.5, c/((u+2)**2*math.log(u+2)))
def ode(c,s2,X,marks):
    g,dg,x,out=0.,1.,0.,{}; dx=0.05
    while x<X+dx:
        k=round(x)
        if abs(x-k)<dx/2 and k in marks: out[k]=g
        a=2/s2*D(x,c)*g; gm=g+dx/2*dg; dm=dg+dx/2*a; am=2/s2*D(x+dx/2,c)*gm
        g+=dx*dm; dg+=dx*am; x+=dx
    return out
def walk1(c,X,marks):
    p,q,out=0.,1.,{}
    for x in range(X+1):
        if x in marks: out[x]=q
        p,q=q,2*q/(1-D(x,c))-p
    return out
def walk2(c,X,marks):   # boundary value problem f(x)=(1-D)(2/3 f(x-1)+1/3 f(x+2)) on [0,X], f=0 below 0, f=1 above X
    # elimination f(x)=A f(x+1)+B f(x+2) upwards, then back substitution
    A,B=[0.]*(X+1),[0.]*(X+1); a0=b0=0.
    for x in range(X+1):
        k=1-D(x,c); den=1-k*2/3*a0      # f(x-1)=a0 f(x)+b0 f(x+1)
        A[x]=k*2/3*b0/den; B[x]=k/3/den; a0,b0=A[x],B[x]
    f1=f2=1.; out={}; lg=0.
    for x in range(X,-1,-1):
        f=A[x]*f1+B[x]*f2; f2,f1=f1,f
        if x in marks: out[x]=f
    return out
marks=[10,100,1000,10000,50000]; X=100000
for name,w,s2 in(("walk1",walk1,1.),("walk2",walk2,2.)):
    for c in(.25*s2,1.):
        f=w(c,X,marks); g=ode(c,s2,50000,marks); r=[f[m]/g[m] for m in marks]
        print(name,"c=%.2f"%c,"f/g normalised:",[round(v/r[-1],4) for v in r]," (g/h)/(log h)^(2c/s2):",[round(g[m]/m/math.log(m)**(2*c/s2),4) for m in marks],flush=True)
