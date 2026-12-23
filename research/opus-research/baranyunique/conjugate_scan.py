# conjugate points for mode chi(|y|)Y_l(y/|y|)Z_m(u), SO(k)xSO(n-k) background, h(y,u)=r(|y|) section support fn
import numpy as np,sys
def scan(n,k,l,m,N=8000,steps=5000,seed=0,spread=4.0,bump=0.0,eps=0.02):
    be=1/(n+1);p0=n*be;d=n-k-1;al=d*p0;ga=be*(k-1);a=(k-1)*(1-be)
    Ll=l*(l+k-2);Lm=m*(m+d-1)
    R=np.random.default_rng(seed)
    pp=np.exp(R.uniform(-spread,spread,N)); g0=np.exp(R.uniform(-spread,spread,N))
    y=np.ones(N);P0=be*pp**ga*g0**(be-1);Pi0=P0*np.sinh(R.uniform(-spread-1,spread+1,N))
    z=0*y; S=np.array([y,pp,P0,Pi0, z,z,z,P0/g0, z,z,P0/g0,z])
    par=np.array([pp,g0,Pi0/P0])
    t0=p0*(d-Lm); q0=p0*(Lm-1)*(Lm-d)
    def f(y,S):
        r,p,P,Pi=S[:4]
        g=(P/(be*y**a*r**al*p**ga))**(1/(be-1)); E=P*g/be; M=ga*E/p
        # first-order form F=f0 chi+f1 chi'+f2 chi''
        f0=t0/r+be*Ll/(p*y); f1=-be*(k-1)/p; f2=-be/g
        # 2nd derivs of density (c = Hessian)
        W=2*be*Ll/(g*p*y)   # coefficient of (chi'-chi/y)^2
        c00=2*E*(f0*f0-q0/r**2-W/y**2-be*(Ll*Ll-(k-2)*Ll)/(p*y)**2+bump/r**2)
        c01=2*E*(f0*f1+W/y+be*Ll/(p*p*y))
        c11=2*E*(f1*f1-W-be*(k-1)/p**2)
        c02=2*E*f0*f2; c12=2*E*f1*f2; c22=2*E*(f2*f2-be/g**2)
        out=[-p,g,Pi+M,al*E/r]
        for j in (4,8):
            c,q,pi1,pi2=S[j:j+4]
            s=(pi2-c02*c-c12*q)/c22
            out+=[q,s,c00*c+c01*q+c02*s,c01*c+c11*q+c12*s-pi1]
        return np.array(out),g,E,M
    idx=np.arange(N);found=np.zeros(N);fy=np.zeros(N);fr=np.zeros(N)
    for it in range(steps):
        k1,g,E,M=f(y,S);r,p,P,Pi=S[:4]
        h=eps/np.sqrt((1+l*l)/y**2+(1+m*m)*(p/r)**2+(g/p)**2*(1+l*l)+(1+m*m+l*l)*g/r+((Pi+M)/P)**2+al*E/r/P+l*l*g/(p*y))
        k2=f(y+h/2,S+h/2*k1)[0];k3=f(y+h/2,S+h/2*k2)[0];k4=f(y+h,S+h*k3)[0]
        S=S+h/6*(k1+2*k2+2*k3+k4);y=y+h
        for j in (4,8):    # rescale harmless
            pass
        D=S[4]*S[9]-S[8]*S[5];sc=np.abs(S[4]*S[9])+np.abs(S[8]*S[5])
        if it==4: sg=np.sign(D)
        hit=np.zeros(len(y),bool)
        if it>5: hit=D*sg<-1e-8*sc
        ok=np.isfinite(S).all(0)&(S[0]>1e-7)&(S[2]>0)&(y<1e8)
        for i in np.where(hit&ok)[0]: found[idx[i]]=1;fy[idx[i]]=y[i];fr[idx[i]]=S[0,i]
        keep=ok&~hit;S=S[:,keep];y=y[keep];idx=idx[keep]
        if it>=4: sg=sg[keep]
        if len(y)==0:break
    return found,par,fy,fr,len(y)
if __name__=="__main__":
    np.seterr(all='ignore')
    for s in sys.argv[2:]:
        v=list(map(int,s.split(',')))
        F,par,fy,fr,left=scan(*v,bump=float(sys.argv[1]))
        i=np.where(F>0)[0];print(v,sys.argv[1],'found',len(i),'left',left,[(par[:,j].round(3),fy[j].round(4),fr[j].round(5)) for j in i[:3]],flush=True)
