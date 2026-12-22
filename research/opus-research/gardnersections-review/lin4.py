# referee: mode-m operator from (1.2) only: dV = -int f kappa/|grad N|^4, rows normalised by the weight at the conormal point (principal symbol -> 1)
from core4 import *
class Lin:
    def __init__(L,m,J,nt,nph,node=None):
        L.m,L.J,L.nt,L.nph=m,J,nt,nph; L.x=np.cos(np.pi*(np.arange(J)+.5)/(2*J)); x,w=leggauss(nt);x=(x+1)/2;w=w/2
        ph=(np.arange(nph)+.5)*np.pi/nph; X,P=np.meshgrid(x,ph,indexing='ij'); L.W=np.repeat(w,nph)*4*np.pi/nph;X=X.ravel();P=P.ravel();Y=np.sqrt(1-X*X)
        L.v=[];L.B=[]
        for s in L.x:
            r=np.sqrt(1-s*s); b2=np.array([0,0,-s,r]);b3=np.eye(4)[0];b1=np.eye(4)[1]
            v=X[:,None]*b2+(Y*np.cos(P))[:,None]*b3+(Y*np.sin(P))[:,None]*b1; v=np.vstack([b2,v]); L.v.append(v)
            L.B.append(basis(v[1:,2],v[1:,3],{m:J})[0])
        T=np.array([b@L.W for b in L.B]); L.R=T   # ball
    def dens(L,prof,a,i):
        s=L.x[i];v=L.v[i];D=np.array([1,1,1,1/a]);nu=D*np.array([0,0,np.sqrt(1-s*s),s]);nu/=np.linalg.norm(nu)
        B=np.linalg.svd(nu[None])[2][1:].T;BD=B*D[:,None];G=prof.jet(v[:,2],v[:,3]);t=v[:,3]
        p=v@BD;b=BD[3]-t[:,None]*p;al=G[0]-t*G[2]; M=(BD.T@BD)[None]-p[:,:,None]*p[:,None,:]
        H=al[:,None,None]*M+G[5][:,None,None]*b[:,:,None]*b[:,None,:]; tr=np.trace(H,axis1=1,axis2=2);tc=.5*(tr**2-(H*H).sum((1,2)))
        g=G[0][:,None]*p+G[2][:,None]*b; return tc/((v/D)**2).sum(1)/((g*g).sum(1))**2
    def mat(L,prof,a):
        T=[]
        for i in range(L.J): d=L.dens(prof,a,i); T.append(L.B[i]@(L.W*d[1:]/d[0]))
        return np.linalg.solve(L.R,np.array(T))
    def sm(L,prof,a,vec=False):
        A=L.mat(prof,a);U,s,V=np.linalg.svd(A);g=np.linalg.slogdet(A)[0]
        return (g,s[-1],s[-2],s[0],V[-1]) if vec else (g,s[-1],s[-2],s[0])
