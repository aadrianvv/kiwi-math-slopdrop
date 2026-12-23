# infinite-order data on the paraboloid 2z=x1^2+x2^2-1 in R^3, summed degree by degree; phi through 0F1 (flint)
import sys,time,math
from flint import acb,arb,ctx,fmpq
from r4_contour import gl
ctx.prec=280; J=acb(0,1); pi=arb.pi(); NM=int(sys.argv[1]); C1=.35; na=50; dig=26
phi=lambda n,s,l:(-l*s/4).hypgeom_0f1(acb(n+1))
q=lambda a:arb(fmpq(a,100)); bell=[1]
for n in range(NM+1): bell.append(sum(math.comb(n,k)*bell[k] for k in range(n+1)))
data={"exp(exp(x1/2)-1)":[arb(fmpq(bell[N],math.factorial(N)*2**N)) for N in range(NM+1)],
      "sum (x1/2)^N/(N!)^(1/10)":[arb(fmpq(1,2**N))/arb(math.factorial(N))**arb(fmpq(1,10)) for N in range(NM+1)]}
w0,w1=q(80),q(-50); h=arb(10)**-8; c0=(q(30),q(20),q(50))
allp=[(w0,w1,(w0*w0+w1*w1-1)/2),c0]+[tuple(c0[j]+(sg*h if i==j else 0) for j in range(3)) for i in range(3) for sg in (1,-1)]
allp+=[(q(120),q(30),q(70)),(q(90),q(90),q(-110)),(q(20),q(10),q(140)),(q(10),q(10),q(-140))]
ab=[]
for p in allp: a=(p[0]**2+p[1]**2+p[2]**2).sqrt(); ab.append(((a-p[2]).mid(),(a+p[2]).mid(),acb(p[0],p[1])))
X=gl(na); th=2*pi/3; S=[]; t0=time.time(); d=lambda v:"%.2e"%float(abs(v).mid())
for N in range(NM+1):
    K=arb(N+3); La=arb(C1)*K*K; P=[]; ex=(C1+3*math.sqrt(C1))*(N+3); pan=int(ex*1.05/(na/6))+1
    for a in range(pan):
        for x,w in X: l=La*(J*th*(a+(x+1)/2)/pan).exp(); P.append((l.mid(),(l*J*w*th/pan).mid()))
    L=arb(.6*na)*K; e=(J*th).exp()
    for a in range(int(2*(dig*2.31+20)/(.6*na))+2):
        for x,w in X: P.append(((La+(a+(x+1)/2)*L)*e,e*w*L))
    tot=[arb(0)]*len(allp); W=[]
    for l,w in P:
        t=acb(1);T=acb(1);r=[]; ee=(l/K).exp()*w/(2*J*pi)
        for i in range(N//2+1):
            if i: t=t*(-l/K)/i; T+=t
            r.append((ee*T*l**(-i-1)).mid())
        W.append(r)
    for i in range(N//2+1):
        n=N-2*i; co=arb(fmpq(math.comb(N,i)*(2 if n else 1),2**N)); m=1
        for a in range(1,i+1): m*=-4*a*(a+n)
        ac=[acb(0)]*len(allp)
        for (l,_),r in zip(P,W):
            ww=r[i]/phi(n,arb(1),-l)
            for k,(R,s,z) in enumerate(ab): ac[k]+=(ww*phi(n,R,-l)*phi(n,s,l)).mid()
        for k,(R,s,z) in enumerate(ab): tot[k]=(tot[k]+co*m*((z**n).real*ac[k].real)).mid()
    S.append(tot)
    if N in (6,12,18,24,30,36,42,48,54,60):
        print("N",N,"%.0fs"%(time.time()-t0),"max|G_N|^(1/N) on ball radius 1.5: %.3f"%float(max(abs(S[N][k]) for k in range(8,12))**(arb(1)/N)))
        for nm,c in data.items():
            val=lambda k:sum((c[M]*S[M][k] for M in range(N+1)),arb(0)); f=((w0/2).exp()-1).exp() if nm[0]=='e' else sum((c[M]*w0**M for M in range(N+1)),arb(0))
            print("  ",nm,"| trace-f",d(val(0)-f),"| last term on ball",d(c[N]*max(abs(S[N][k]) for k in range(8,12))),"| Lap",d((sum((val(k) for k in range(2,8)),arb(0))-6*val(1))/h**2),"| values",*["%.12f"%float(val(k)) for k in range(8,12)],flush=True)
