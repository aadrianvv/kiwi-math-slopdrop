# 2D test of (1.1) with oscillating I: phi(x)=|x| g(u), u=log 1/|x|, g=a cos(b log u)/u ; half strip, v=e^{-u}w
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, sys
def run(a,b,U=200.,u0=3.,N=2400,M=30):
    u=np.linspace(u0,U,N+1); du=u[1]-u[0]; de=1./M
    g=lambda s:a*np.cos(b*np.log(s))/s
    s=u.copy()
    for _ in range(60): s=u+0.5*np.log1p(g(s)**2)   # u=log1/r, r=|x|sqrt(1+g^2)
    h=np.pi/2-np.arctan(g(s)); h1=np.gradient(h,du); h2=np.gradient(h1,du)
    idx=lambda i,j:(i-1)*M+j
    R,C,V=[],[],[]; rhs=np.zeros((N-1)*M)
    def add(r,i,j,c):
        if j==M: return
        if j==-1: j=1
        if i==0: rhs[r]-=c*np.cos(np.pi/2*j*de); return
        if i==N: i=N-1            # w_u=0 at the far end
        R.append(r);C.append(idx(i,j));V.append(c)
    for i in range(1,N):
        p=h1[i]/h[i]; q=2*p*p-h2[i]/h[i]
        for j in range(M):
            e=j*de; r=idx(i,j)
            # w_uu-2w_u+w -2ep(w_ue - w_e)+(e^2p^2+1/h^2)w_ee+e q w_e
            A=1/du**2; B=(e*e*p*p+1/h[i]**2)/de**2; D=(2*e*p+e*q)/(2*de); K=-2*e*p/(4*du*de)
            add(r,i+1,j,A-1/du); add(r,i-1,j,A+1/du); add(r,i,j,1-2*A-2*B)
            add(r,i,j+1,B+D); add(r,i,j-1,B-D)
            if K: add(r,i+1,j+1,K);add(r,i-1,j-1,K);add(r,i+1,j-1,-K);add(r,i-1,j+1,-K)
    n=(N-1)*M
    w=sl.spsolve(sp.csc_matrix((V,(R,C)),shape=(n,n)),rhs).reshape(N-1,M)[:,0]
    G=(a/b)*np.sin(b*np.log(u)) if b else a*np.log(u)
    I=2*(G-G[0])
    for t in (10,20,30,50,70,100,130,160,185):
        k=int(round((t-u0)/du)); print(f"u={u[k]:7.2f} I={I[k]:8.4f} log(v/t)={np.log(w[k-1]):8.4f}  +I/pi={np.log(w[k-1])+I[k]/np.pi:8.4f}")
for M,N in ((20,1600),(30,2400)):
    for a,b in ((1.,4.),(1.,0.),(-1.,0.),(0.,1.)):
        print("a,b,M,N",a,b,M,N); run(a,b,N=N,M=M)
