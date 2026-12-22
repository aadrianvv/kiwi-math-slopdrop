# referee's own linear code: mode-m matrix of R^{-1}(T_B/J^2) for gauge g^4=r^4+b r^2 z^2+z^4, stretched by a. 80-bit.
import numpy as np, sys
from numpy.polynomial.legendre import leggauss
L=np.longdouble; PI=L('3.14159265358979323846264338327950288')
def gauss(n):
    x,w=leggauss(n); x=x.astype(L)
    for _ in range(3):
        p0=np.ones_like(x);p1=x.copy()
        for k in range(2,n+1): p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/L(k)
        dp=n*(x*p1-p0)/(x*x-1); x=x-p1/dp
    p0=np.ones_like(x);p1=x.copy()
    for k in range(2,n+1): p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/L(k)
    dp=n*(x*p1-p0)/(x*x-1); return x,2/((1-x*x)*dp*dp)
def leg(m,N,x):
    """N functions l=m,m+2,..; orthonormal on (-1,1)"""
    x=np.asarray(x,L); c=L(1)/2
    for k in range(1,m+1): c*=L(2*k+1)/L(2*k)
    a=np.sqrt(c)*(1-x*x)**(m//2); b=x*np.sqrt(L(2*m+3))*a; out=[a]; 
    for l in range(m+2,m+2*N-1):
        A=np.sqrt(L(4*l*l-1)/L(l*l-m*m)); C=np.sqrt(L((l-1)**2-m*m)/L(4*(l-1)**2-1))
        a,b=b,A*(x*b-C*a)
        if (l-m)%2==0: out.append(b)
    return np.array(out[:N])
def Pl0(ls):
    o=[]
    for l in ls:
        v=L(1)
        for k in range(1,l//2+1): v*=-L(2*k-1)/L(2*k)
        o.append(v)
    return np.array(o)
def gauge4(b):
    def f(t):
        T=t*t; h=(1-T)**2+b*T*(1-T)+T*T; h1=-4*t*(1-T)+b*(2*t-4*t*T)+4*t*T; h2=-4+12*T+b*(2-12*T)+12*T
        q=h**L(.25); q1=h1/(4*h)*q; q2=q*(h2/(4*h)-3*h1*h1/(16*h*h)); return q,q1,q2
    return f
def matrix(prof,a,m,N,ns,nth):
    x,w=gauss(ns); k=x>0; s=x[k]; w=w[k]*2
    if m%2: raise ValueError
    th=(np.arange(nth)+L(.5))*PI/(2*nth); c=L(a)**2-1
    r=np.sqrt(1-s*s); t=r[:,None]*np.cos(th); e=(r[:,None]*np.sin(th))**2; c2=1-t*t; X=e/c2
    q,q1,q2=prof(t); la=q-t*q1; mu=q-t*q1+c2*q2; p2=c2*q1*q1
    assert mu.min()>0 and la.min()>0
    B=q*(mu*X+la*(1-X))/(q*q+p2*X+c*X*c2*la*la)**L(1.5)
    C=np.clip(s[:,None]*t/(r[:,None]*np.sqrt(c2)),-1,1)
    Tm=np.ones_like(C);T1=C.copy()
    A0,A1=np.ones_like(C),C.copy()
    for _ in range(m): A0,A1=A1,2*C*A1-A0
    ker=B*A0*(2*PI/nth)   # sum over whole circle (4 quarters)
    Ps=leg(m,N,s); M=np.zeros((N,N),L)
    for i in range(len(s)): M+=w[i]/1*np.outer(Ps[:,i],leg(m,N,t[i])@ker[i])
    ls=m+2*np.arange(N); return M/(2*PI*Pl0(ls))[:,None]
def lu(M):
    A=M.copy();n=len(A);sg=1;p=np.arange(n)
    for k in range(n):
        j=k+np.argmax(abs(A[k:,k]))
        if j!=k: A[[k,j]]=A[[j,k]];p[[k,j]]=p[[j,k]];sg=-sg
        A[k+1:,k]/=A[k,k];A[k+1:,k+1:]-=np.outer(A[k+1:,k],A[k,k+1:])
    return A,p,sg*int(np.prod(np.sign(np.diag(A)).astype(float)))
def solve(F,b):
    A,p,_=F;y=b[p].astype(L);n=len(A)
    for k in range(n): y[k]-=A[k,:k]@y[:k]
    for k in range(n-1,-1,-1): y[k]=(y[k]-A[k,k+1:]@y[k+1:])/A[k,k]
    return y
def small(M):
    F=lu(M);Ft=lu(M.T);v=np.ones(len(M),L)
    for _ in range(12):
        v/=np.sqrt(v@v);u=solve(Ft,v);u=solve(F,u);lam=np.sqrt(np.sqrt(u@u));v=u
    return F[2],1/lam,v/np.sqrt(v@v)
if __name__=="__main__":
    M=matrix(gauge4(L(2)),1,4,12,40,60);print("ball: max|M-I|",float(abs(M-np.eye(12)).max()))
    for b in (2,.5,.1,.02):
        for a in (3,6,10,14,20):
            for N in (60,100):
                sg,sm,_=small(matrix(gauge4(L(b)),a,4,N,2*N+60,max(100,16*a)));print(b,a,N,sg,"%.3e"%float(sm),flush=True)
