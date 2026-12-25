import numpy as np
from scipy.interpolate import CubicSpline
pi=np.pi
def s1(r,z,t,R1):
    v=np.arctan2(r,z); p=np.hypot(r,z)
    al=v-t              # atan(p'/p)
    p1=p*np.tan(al)
    # curvature: k=(p^2+2p1^2-p p2)/(p^2+p1^2)^1.5
    w=(p*p+p1*p1)**1.5
    p2=(p*p+2*p1*p1-w/R1)/p
    P=2-p; v2=pi-v; P2=-p2; P1=p1
    k=(P*P+2*P1*P1-P*P2)/(P*P+P1*P1)**1.5
    return P*np.sin(v2),P*np.cos(v2),v2-np.arctan(P1/P),1/k
def s2(r,z,t,R1,C,zstart):
    # arc listed from the end that is already attached; new arc attached at zstart
    S=R1*r/np.sin(t); S2=2*C-S
    t2=pi-t
    q=2*C*np.sin(t)**2-r*r
    if (q<=0).any(): return None
    r2=np.sqrt(q); R=S2*np.sin(t2)/r2
    f=CubicSpline(-t2 if t2[-1]<t2[0] else t2,R*np.sin(t2)) 
    sgn=-1 if t2[-1]<t2[0] else 1
    x=sgn*t2
    F=f.antiderivative()
    z2=zstart-sgn*(F(x)-F(x[0]))
    return r2,z2,t2,R
def run(thspan,Rf,n=200,steps=60,verbose=False):
    # arc A : normals from pi/2 to pi/2+thspan, Rf(x) x in[0,1]
    x=(1-np.cos(np.linspace(0,pi,n)))/2
    t=pi/2+thspan*x; R=Rf(x)
    I=CubicSpline(t,R*np.cos(t)).antiderivative(); J=CubicSpline(t,R*np.sin(t)).antiderivative()
    rC=1-I(t[-1]); C=rC**2
    r=rC+I(t); z=-J(t); z=z-z[-1]
    A=(r,z,t,R); arcs=[A]; ok=True
    # upper: B0=s2(A) attached at p2 (index0), listed from p2 upward
    cur=A; end='s2'
    # sequence: A -s2-> up1 -s1-> low2 -s2-> up3...   and A -s1-> low1 -s2-> up2 -s1-> low3 ...
    up=[];low=[]
    U=s2(*A,C,A[1][0]) 
    if U is None: return C,0,arcs
    L=s1(*[a[::-1] for a in A]) # from p1 downward
    k=0
    while k<steps:
        for X in (U,L):
            if (X[3]<=0).any() or not np.isfinite(X[3]).all() : return C,k,arcs
        arcs+= [U,L]
        # next upper attaches to end of U: = s2(L)  (L starts at p1 -> s2(p1)=end of U)
        U2=s2(*L,C,U[1][-1])
        L2=s1(*U)   # U starts p2 -> s1(p2)=end of L
        if U2 is None: return C,k,arcs
        U,L=U2,L2; k+=1
    return C,k,arcs
if __name__=="__main__":
    for th in (0.02,0.05,0.1,0.2,0.4):
        for a in (0.6,0.8,1,1.2,1.5):
          for b in (-.5,0,.5):
            C,k,arcs=run(th,lambda x:a*(1+b*(2*x-1)))
            U=arcs[-2] if len(arcs)>1 else arcs[-1]
            print(th,a,b,"C",round(C,4),"steps",k,"th",U[2][-1].round(3),"r",U[0][-1].round(3),"z",U[1][-1].round(3),"R",U[3].min().round(3),U[3].max().round(3))
