from elliptic import *; import time
setp(400); eps=mpfr(2)**-400; h=mpfr(10)**-15; D=mpfr('0.7')
def lap(F,P):
    c=F(*P); s=-2*len(P)*c
    for i in range(len(P)):
        for sg in (1,-1): Q=list(P);Q[i]+=sg*h; s+=F(*Q)
    return s/h**2,c
f=lambda v:"%.1e"%float(abs(v))
lam=9*cis(mpfr('1.9')); ze=mpc('0.55')*cis(mpfr('0.7'))*2
for n,c in ((2,'c'),(3,'s'),(1,'c'),(4,'s')):
    t0=time.time(); m=Mode(lam,ze,n,D,c); 
    y=[mpfr('.6'),mpfr('-.35')]; S=y[0]**2+y[1]**2; w=mpc(*y)**n; w=w.real if c=='c' else w.imag
    v=m.H(y[0],gmpy2.sqrt(1+D)*y[1],(S-1)/2,eps)
    print("H",n,c,"N",len(m.ks),"trace err",f(v-phi(n,2,S,lam,ze**2,eps)*w),"tail u_J",f(m.u(m.mu0*2)[-1]))
    for name,P in (("inside",(.3,.25,.1)),("across focal set",(3.3e-16,.2,.6)),("near Z",(1e-3,.2,.2**2/1.4)),("outside",(.7,.8,-.6)),("far",(1.5,-1,1))):
        L,v=lap(lambda a,b,d:m.H(a if a!=0 else mpfr(10)**-28,b,d,eps),[mpfr(q) for q in P]); print("  ",name,"|H|",f(v),"(Lap+ze^2)H",f(L+ze**2*v))
    m=Mode(lam,mpc(0),n,D,c); th=mpfr(1.2)
    print("  U trace",f(m.U(gmpy2.cos(th),gmpy2.sqrt(1+D)*gmpy2.sin(th))-(gmpy2.cos(n*th) if c=='c' else gmpy2.sin(n*th))),end=' ')
    for P in ((.3,.25),(3.3e-16,.4),(1.3,-1.6)):
        L,v=lap(m.U,[mpfr(q) for q in P]); print("(Lap-lam)U",f(L-lam*v),end=' ')
    print("%.0fs"%(time.time()-t0),flush=True)
