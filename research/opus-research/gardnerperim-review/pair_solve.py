from pair import *
p,m0,a0,amp=int(sys.argv[1]),float(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4])
prof=fam(m0,p); _,_,v0=small(matrix(prof,a0,4,40,260,150)); v0=v0/v0[1]
def verify(modes,N,co,a,seed=1):
    """independent random planes, finer quadrature"""
    rng=np.random.default_rng(seed); Q=Sys(prof,modes,N,8,300,4); c=a*a-1; d=[];D0=[];mn=9
    for i in range(300):
        s=L(rng.random()) if i%3 else L(1)-L(10)**(-L(4)*L(rng.random())); ph=L(rng.random()*np.pi)
        P,M=Q.length(co,c,s,ph,300); d.append(abs(P[0]-M[0])/P[0])
        P0,_=Q.length(0*co,c,s,ph,300); D0.append(abs(P[0]-P0[0])/P0[0])
        t,tp,pp,az,rho,rt=Q.pts(s,ph,300);G,_=Q.basis(t,tp,pp,az)
        for sg in (1,-1):
            q=(1/(rho*(1+sg*(co@G)))).astype(float);k=np.fft.rfftfreq(300,1/300)*2;qq=np.fft.irfft(np.fft.rfft(q)*(1-k*k),300);mn=min(mn,qq.min())
    return float(max(d)),float(max(D0)),mn
out=[]
for modes,N,ns,nth,J in (((4,12,20),40,140,130,8),((4,12,20,28),55,180,170,10),((4,12,20,28),70,220,200,10)):
    S=Sys(prof,modes,N,ns,nth,J); co=np.zeros(len(modes)*N,L); co[:40]=amp*v0
    co,a,Jm=newton(S,co,L(a0),amp,1,5)
    print("modes",modes,"N",N,"a=%.16f"%float(a),"|g| by mode",[float(abs(co[i*N:(i+1)*N]).max()) for i in range(len(modes))],"tail",float(abs(co[N-3:N]).max()))
    r=verify(modes,N,co,a);t=np.linspace(0,1,400).astype(L)
    print("   max |L+-L-|/L on 300 random planes %.2e ; |L+-L0|/L0 %.2e ; min(q+q'') %.4f ; sup|g| about %.3e"%(*r,float(abs(co[:N]@leg(4,N,t)).max())),flush=True)
    out.append((modes,N,co,a))
modes,N,co,a=out[1]
for da in (.05,-.05,.01): # same solve with a frozen off the solution: least achievable difference
    print("same g, a shifted by",da,": max rel diff %.2e"%verify(modes,N,co,a+L(da))[0])
np.save("pairconv_%d.npy"%p,np.array([co]))
