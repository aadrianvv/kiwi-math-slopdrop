# contour solutions with elliptic sections: EC3 = {x1^2+x2^2/1.7=1} x R ; EP3: 2z=x1^2+x2^2/1.7-1  (both in R^3)
from elliptic import *; import time
setp(300); eps=mpfr(2)**-300; D=mpfr('0.7'); C1=mpfr('0.3'); h=mpfr(10)**-9
d=lambda v:"%.2e"%float(abs(v))
def run(kind,n,b,cls='c'):
    t0=time.time(); K=mpfr(n+(b if kind=='EC3' else 2*b+2)+1); P=nodes(K,C1*K*K,40,16)
    if kind=='EC3': j,e=divmod(b,2); fac=(-1)**j*gmpy2.factorial(b)
    else:
        j=b; fac=mpfr(1)
        for a in range(1,b+1): fac*=-4*a*(a+n)
    def S(l,t):
        a=mpc(1);s=mpc(1);i=0;q=-l*t*t
        while True:
            i+=1;a*=q/((2*i+e)*(2*i-1+e));s+=a
            if abs(a)<eps and 4*i*i>abs(q): return s*t**e
    if kind=='EC3':
        th=mpfr('1.1'); W=[gmpy2.cos(th),gmpy2.sqrt(1+D)*gmpy2.sin(th),mpfr('.6')]; ex=(gmpy2.cos(n*th) if cls=='c' else gmpy2.sin(n*th))*mpfr('.6')**b; N=n+b
    else:
        y=(mpfr('.6'),mpfr('-.35')); s=y[0]**2+y[1]**2; W=[y[0],gmpy2.sqrt(1+D)*y[1],(s-1)/2]; q=mpc(*y)**n; ex=(q.real if cls=='c' else q.imag)*s**b; N=n+2*b
    Pt=[mpfr('3e-10'),mpfr('.2'),mpfr('.6')]; pts=[W,Pt]
    for i in range(3):
        for sg in (1,-1): Q=list(Pt);Q[i]+=sg*h; pts.append(Q)
    V=((.3,.9,.3),(.9,.3,.3),(.6,0.01,-.8),(.6,.01,.8),(.01,.6,.8))
    for A in (1,2): pts+=[[A*mpfr(v) for v in w] for w in V]
    tot=[mpfr(0)]*len(pts)
    for l,w in P:
        m=Mode(l,mpc(0),n,D,cls,prec=300); ww=fac*w*wt(l,K,j)
        for q,p in enumerate(pts): tot[q]+=(ww*(m.U(p[0],p[1])*S(l,p[2]) if kind=='EC3' else m.H(*p,eps))).real
    L=sum(tot[2:8])-6*tot[1]; sp=[max(map(abs,tot[8:13])),max(map(abs,tot[13:18]))]
    print(kind,"data n=%d%s,%d"%(n,cls,b),"deg",N,"nodes",len(P),"trace err",d(tot[0]-ex),"val at focal pt",d(tot[1]),"Lap",d(L/h**2),"sup^(1/N) A=1,2:",*["%.3f"%float(v**(mpfr(1)/N)) for v in sp],"%.0fs"%(time.time()-t0),flush=True)
for s in sys.argv[1:]:
    a=s.split(","); run(a[0],int(a[1]),int(a[2]),*a[3:])
