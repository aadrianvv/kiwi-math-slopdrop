# referee code, n=4. Bodies {x: N(Dx)<=1}, D=diag(1,1,1,1/a), N(v)=|v| G(s,t), s=v3/|v|, t=v4/|v| (symmetry O(2)xO(1)xO(1)).
# V1 of a 3-dim section L (gauge N): const * int_{S^2} N kappa/|grad N|^4 du, kappa=tr cof Hess N /|x|^2 (homogeneous of degree -3)
import numpy as np
from numpy.polynomial.legendre import leggauss
def jmul(p,q): # product of 2-jets (v,s,t,ss,st,tt)
    return np.array([p[0]*q[0],p[1]*q[0]+p[0]*q[1],p[2]*q[0]+p[0]*q[2],p[3]*q[0]+2*p[1]*q[1]+p[0]*q[3],
        p[4]*q[0]+p[1]*q[2]+p[2]*q[1]+p[0]*q[4],p[5]*q[0]+2*p[2]*q[2]+p[0]*q[5]])
def var(s,t):
    o=np.ones_like(s);z=0*o; return np.array([s,o,z,z,z,z]),np.array([t,z,o,z,z,z]),np.array([1-t*t,z,-2*t,z,z,-2*o])
def geg(l,J,T): # Gegenbauer C_j^{l}, even j=0,2,..,2J-2, as jets, scaled to have unit L2 norm for weight (1-t^2)^(l-1/2)
    from scipy.special import gammaln
    one=np.zeros_like(T);one[0]=1; a=one;b=2*l*T;out=[a]
    for j in range(2,2*J-1):
        a,b=b,(2*(j+l-1)*jmul(T,b)-(j+2*l-2)*a)/j
        if j%2==0: out.append(b)
    j=2*np.arange(J); ln=np.log(np.pi)+(1-2*l)*np.log(2)+gammaln(j+2*l)-gammaln(j+1)-np.log(j+l)-2*gammaln(l)
    return [o*np.exp(-x/2) for o,x in zip(out,ln)]
def leg(M,S,R): # homogenised Legendre r^m P_m(s/r), m=0..M
    one=np.zeros_like(S);one[0]=1; out=[one,S]
    for m in range(1,M): out.append(((2*m+1)*jmul(S,out[m])-m*jmul(R,out[m-1]))/(m+1))
    return out
def basis(s,t,modes): # modes: dict m->J ; returns (6,nb,nodes)
    S,T,R=var(s,t); H=leg(max(max(modes),1),S,R); out=[]
    for m,J in modes.items():
        for c in geg(m+1,J,T): out.append(jmul(H[m],c))
    return np.array(out).transpose(1,0,2)
class Prof: # q(t)=sum A_k t^{2k}
    def __init__(p,A): p.A=np.array(A,float)
    def jet(p,s,t):
        c=np.zeros(2*len(p.A)-1); c[::2]=p.A; P=np.polynomial.polynomial; z=0*t
        return np.array([P.polyval(t,c),z,P.polyval(t,P.polyder(c)) if len(c)>1 else z,z,z,P.polyval(t,P.polyder(c,2)) if len(c)>2 else z])
def fam(m0,p): # q+q'' (in latitude) = const*(m0+t^{2p}), q(0)=1
    A=[0.]*(p+2)
    for k in range(p,-1,-1): A[k]=((1. if k==p else m0 if k==0 else 0.)-(2*k+2)*(2*k+1)*A[k+1])/(1-4*k*k)
    return Prof(np.array(A[:p+1])/A[0])
class Sec:
    def __init__(S,nu,a,nt,nph):
        D=np.array([1,1,1,1/a]); nu=np.asarray(nu,float); nu=nu/np.linalg.norm(nu); S.D=D
        n1=nu/D; n1/=np.linalg.norm(n1); e4=np.eye(4)[3]
        b2=e4-n1*n1[3]; b2/=np.linalg.norm(b2); b1=np.eye(4)[1]; M=np.array([n1,b2,b1]); b3=np.linalg.svd(M)[2][3]
        x,w=leggauss(nt); x=(x+1)/2;w=w/2; ph=(np.arange(nph)+.5)*np.pi/nph
        X,P=np.meshgrid(x,ph,indexing='ij'); W=np.repeat(w,nph)*4*np.pi/nph; X=X.ravel();P=P.ravel(); Y=np.sqrt(1-X*X)
        v=X[:,None]*b2+(Y*np.cos(P))[:,None]*b3+(Y*np.sin(P))[:,None]*b1; S.v=v; S.s=v[:,2]; S.t=v[:,3]
        B=np.linalg.svd(nu[None])[2][1:].T; E=np.array([b1,b2,b3]).T; j=abs(np.linalg.det(B.T@(E/D[:,None])))
        S.w=W*j/((v/D)**2).sum(1); BD=B*D[:,None]  # rows of BD: D e_i in basis
        S.p=v@BD; S.as_=BD[2]-S.s[:,None]*S.p; S.at=BD[3]-S.t[:,None]*S.p
        S.M=(BD.T@BD)[None]-S.p[:,:,None]*S.p[:,None,:]
    def val(S,G,lin=False):
        s,t=S.s,S.t; al=G[0]-s*G[1]-t*G[2]; a,b=S.as_,S.at
        out=lambda x,y:x[:,:,None]*y[:,None,:]
        H=al[:,None,None]*S.M+G[3][:,None,None]*out(a,a)+G[4][:,None,None]*(out(a,b)+out(b,a))+G[5][:,None,None]*out(b,b)
        tr=np.trace(H,axis1=1,axis2=2); tc=.5*(tr**2-(H*H).sum((1,2))); g=G[0][:,None]*S.p+G[1][:,None]*a+G[2][:,None]*b
        g2=(g*g).sum(1); f=G[0]*tc/g2**2; V=S.w@f; S.mincurv=(tc.min(),tr.min())
        if not lin: return V
        C=tr[:,None,None]*np.eye(3)-H; q=S.w*G[0]/g2**2; r=-4*S.w*G[0]*tc/g2**3
        cM=q*(C*S.M).sum((1,2)); Ca=np.einsum('nij,nj->ni',C,a); Cb=np.einsum('nij,nj->ni',C,b)
        c=np.array([S.w*tc/g2**2+cM+r*(g*S.p).sum(1), -s*cM+r*(g*a).sum(1), -t*cM+r*(g*b).sum(1), q*(Ca*a).sum(1),2*q*(Ca*b).sum(1),q*(Cb*b).sum(1)])
        return V,c
def Tmat(prof,a,m,J,nt=80,nph=24): # mode-m operator (columns basis, rows collocation), nu'=e3
    x=np.cos(np.pi*(np.arange(J)+.5)/(2*J)); R=np.zeros((J,J))
    for i,s in enumerate(x):
        S=Sec([0,0,np.sqrt(1-s*s),s/a],a,nt,nph)   # nu proportional to D n1
        V,c=S.val(prof.jet(S.s,S.t),True); R[i]=np.einsum('kn,kbn->b',c,basis(S.s,S.t,{m:J}))
    return R
