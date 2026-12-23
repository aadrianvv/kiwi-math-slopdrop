from p1 import *
from scipy.special import eval_gegenbauer
def direction(f,a):  # f: cos coeffs of psi; returns gx,gy coefficients of f N* + w gamma*'
    M=len(f)+2; gx=np.zeros(M); gy=np.zeros(M)
    for mm,fm in enumerate(f):
        if fm==0: continue
        B=0 if mm==0 else fm/np.tan(a)/np.tan(mm*a)
        # f cos u - w sin u ; f sin u + w cos u
        gx[mm+1]+=fm/2; gx[abs(mm-1)]+=fm/2
        gy[mm+1]+=fm/2
        if mm>1: gy[mm-1]-=fm/2
        if mm==0: gy[1]+=fm/2
        # -B sin(mu) sin u = -B/2 (cos(m-1)-cos(m+1)); B sin(mu)cos u=B/2(sin(m+1)+sin(m-1))
        gx[abs(mm-1)]-=B/2; gx[mm+1]+=B/2; gy[mm+1]+=B/2
        if mm>1: gy[mm-1]+=B/2
    return gx,gy
def zc(n,l):  # cos coeffs of Z_l(cos u)
    lam=(n-2)/2; u=2*np.pi*np.arange(64)/64; v=eval_gegenbauer(l,lam,np.cos(u))/eval_gegenbauer(l,lam,1.)
    c=np.fft.rfft(v).real/64*2; c[0]/=2; c[abs(c)<1e-15]=0; return c[:l+1]
base=lambda M:(np.eye(M)[1],np.eye(M)[1])
for n,h in [(3,np.sqrt(.6)),(5,np.sqrt(3/7)),(6,np.sqrt(3/8)),(9,np.sqrt(3/11))]:
    P=setup(n,h,8); lam,a=P['lam'],P['a']; t=1e-4
    def kap(gx,gy): return reduction(objects(gx,gy,P),P)[0]
    out=[]
    for mm in (2,4,8,10):
        f=np.zeros(mm+1); f[mm]=1; dx,dy=direction(f,a); b=base(len(dx))
        num=(kap(b[0]+t*dx,b[1]+t*dy)-kap(b[0]-t*dx,b[1]-t*dy))/(2*t)
        out.append((round(num,6),round(-lam*(n-4)/4*mm/np.tan(a),6)))
    # Lemma 7
    P=setup(n,h,60); dx,dy=direction(zc(n,3),a); b=base(len(dx)); L=[]
    for s in (t,-t):
        o=objects(b[0]+s*dx,b[1]+s*dy,P); M=Lmat(two(o['b']),P)
        T=P['c']*M*(P['k'][None,:]**(-lam))     # H T H^-1
        qerr=abs(o['q']-h).max()
        L.append([T[3,l]-0 for l in (0,8,10)]+[qerr, o['n1']])
    num=[(L[0][i]-L[1][i])/(2*t) for i in range(3)]
    # subtract d/dt of [Z_{2i}(h) Z_{2i}(n1)]_3
    from numpy.polynomial.legendre import leggauss
    xs=x
    for i,l in ((1,8),(2,10)):
        d=(eval_gegenbauer(l,lam,L[0][4])-eval_gegenbauer(l,lam,L[1][4]))/(2*t)/eval_gegenbauer(l,lam,1.)*P['Z'][l]
        # project on Z_3 with weight sin^{n-2}
        w=abs(np.sin(xs))**(n-2) ; Z3=eval_gegenbauer(3,lam,np.cos(xs))/eval_gegenbauer(3,lam,1.)
        c=np.fft.rfft  # Fourier coefficient route: d is an even trig polynomial -> use A matrices column 0
        co=F(d); cs=np.array([co[0].real]+[2*co[q].real for q in range(1,24)])
        A=[np.eye(60),P['G']]
        for p in range(1,24): A.append(2*P['G']@A[-1]-A[-2])
        num[i]-=sum(cs[q]*A[q][3,0] for q in range(24))
    dZ=(6*h*h*(3*0)+0)
    e=1e-6; Z3=lambda s: eval_gegenbauer(3,lam,s)/eval_gegenbauer(3,lam,1.)
    print("n",n,"Lemma8 (numeric,formula):",out); print("   Lemma7 y0,y1,y2 coefficients:",np.round(num,6)," formula -hZ3'(h)=",round(-h*(Z3(h+e)-Z3(h-e))/(2*e),6)," max|H| on path",L[0][3])
