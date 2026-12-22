# reproduce author's discretisation; separate the pure grid (quadrature) error from the search result
import numpy as np
from scipy.optimize import linprog
import sys
star=lambda b:b-np.sin(b)*np.sqrt(1-np.sin(b)**2/4)
def ops(N):
    th=(np.arange(N)+.5)*2*np.pi/N; dt=2*np.pi/N
    f=np.fft.fftfreq(N,1/N); 
    # author's form
    G=np.zeros(N); j=np.abs(f)!=1; G[j]=1/(1-f[j]**2)
    A0=lambda q:.5*np.sum(q*np.real(np.fft.ifft(np.fft.fft(q)*G)))*dt
    return th,dt,G,A0
def exact_area(q,N):
    # exact area of the body with piecewise constant density q (closed): shoelace + local caps, no FFT
    dt=2*np.pi/N; th=(np.arange(N)+.5)*dt
    ch=2*np.sin(dt/2)*q; e=np.stack([-np.sin(th)*ch,np.cos(th)*ch],1)
    P=np.vstack([[0,0],np.cumsum(e,0)]); err=np.hypot(*P[-1])
    poly=.5*np.sum(P[:-1,0]*P[1:,1]-P[1:,0]*P[:-1,1])
    return poly+.5*np.sum(q*q)*(dt-np.sin(dt)),err
rng=np.random.default_rng(1)
for k,Ns in ((4,(120,240,480,960)),(6,(180,360,720)),(8,(240,480,960))):
  for N in Ns:
    th,dt,G,A0=ops(N); per=N//2; Ac=np.zeros((per,N)); Ac[np.arange(per),np.arange(per)]=1; Ac[np.arange(per),np.arange(per)+per]=1
    eq=np.array([np.cos(th),np.sin(th),np.ones(N)]); be=[0,0,2*np.pi/k/dt]
    best=(9,None)
    H=lambda q:np.real(np.fft.ifft(np.fft.fft(q)*G))
    for _ in range({120:60,180:60,240:50,360:40}.get(N,20)):
        q=rng.normal(size=N); c=H(q)*rng.uniform(1,30)+.02*rng.normal(size=N); last=9
        for it in range(40):
            R=linprog(c,A_ub=Ac,b_ub=[1]*per,A_eq=eq,b_eq=be,bounds=(0,1),method='highs'); q=R.x; c=H(q); v=.5*np.sum(c*q)*dt
            if v>last-1e-13: break
            last=v
            Q=q
        ea=exact_area(Q,N)[0]
        if ea<best[0]: best=(ea,last,exact_area(Q,N)[1])
    print(f"k={k} N={N} A*={star(np.pi/k):.8f} exact area of best grid body={best[0]:.8f} (closure {best[2]:.1e}) diff*N^2={(best[0]-star(np.pi/k))*N*N:.3f} author's FFT value of same body={best[1]:.8f}",flush=True)
