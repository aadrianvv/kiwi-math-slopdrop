# solve V(q+f)=V(q-f) for f in all even modes 0..M (n=4, symmetry O(2)xO(1)xO(1)); unknown f and a; one coefficient of f fixed
import sys,time
from lin4 import *
p,m0,a0=14,.015,1.529399431
class Sys:
    def __init__(S,Lm,M,Ns,Nm,nt,nph):
        S.modes={m:(Lm-m)//2+1 for m in range(0,M+1,2)}; S.nt,S.nph=nt,nph
        k=np.arange(1,2*Ns+1); th=k*np.pi/(2*Ns+1); x=np.cos(th); k=x>0; S.s=x[k]; ws=2*(np.pi/(2*Ns+1)*np.sin(th)**2)[k]
        y,w=leggauss(2*Nm); y,w=y[y>0],2*w[y>0]
        S.ij=[(s,m) for s in S.s for m in y]; W=np.array([a*b for a in ws for b in w])
        s=np.array([i[0] for i in S.ij]);mu=np.array([i[1] for i in S.ij])
        Y=basis(np.sqrt(1-s*s)*mu,s,S.modes)[0]; ell=np.concatenate([m+2*np.arange(J) for m,J in S.modes.items()]); mm=np.concatenate([np.full(J,m) for m,J in S.modes.items()])
        S.ell,S.mm=ell,mm; lam=-(-1.)**(ell/2)*4*np.pi/(ell+1); S.P=Y*W*((2*mm+1)/2/lam)[:,None]   # projection incl. R^{-1}
        L=Lin.__new__(Lin); S.nb=len(ell)
    def nu(S,s,m,a): return np.array([np.sqrt((1-s*s)*(1-m*m)),0,np.sqrt(1-s*s)*m,s/a])
    def beta(S,prof,a):  # conormal weight, base body
        L=Lin.__new__(Lin); L.x=S.s; L.v=[np.array([[0,0,-s,np.sqrt(1-s*s)]]) for s in S.s]
        b=np.array([L.dens(prof,a,i)[0] for i in range(len(S.s))]); return np.repeat(b,len(S.ij)//len(S.s))
    def res(S,prof,c,a,jac=True,da=1e-4):
        E=np.zeros(len(S.ij));Ea=0*E;K=np.zeros((len(S.ij),S.nb)); V0=0*E; mc=9
        for i,(s,m) in enumerate(S.ij):
            Q=Sec(S.nu(s,m,a),a,S.nt,S.nph); b=basis(Q.s,Q.t,S.modes); g=np.einsum('kbn,b->kn',b,c); q=prof.jet(Q.s,Q.t)
            Vp,cp=Q.val(q+g,True);mc=min(mc,*Q.mincurv);Vm,cm=Q.val(q-g,True);mc=min(mc,*Q.mincurv); E[i]=(Vp-Vm)/2; V0[i]=(Vp+Vm)/2
            K[i]=np.einsum('kn,kbn->b',(cp+cm)/2,b)
            r=[]
            for h in (da,-da):
                Q=Sec(S.nu(s,m,a+h),a+h,S.nt,S.nph); r.append(Q.val(q+g)-Q.val(q-g))   # v-nodes unchanged with a
            Ea[i]=(r[0]-r[1])/4/da
        return E,K,Ea,V0,mc
if __name__=="__main__":
    amp=float(sys.argv[1]); Lm,M,Ns,Nm,nt,nph=map(int,sys.argv[2:8]); prof=fam(m0,p); S=Sys(Lm,M,Ns,Nm,nt,nph)
    print("nb",S.nb,"nu",len(S.ij),flush=True); be=S.beta(prof,a0)
    if len(sys.argv)>8:
        z=np.load(sys.argv[8]); a=float(z['a']); c=np.zeros(S.nb); old={(m,l):x for m,l,x in zip(z['mm'],z['ell'],z['c'])}
        for i in range(S.nb): c[i]=old.get((S.mm[i],S.ell[i]),0)
        f=amp/abs(c).max(); c=c*f
    else:
        J=S.modes[4]; L=Lin(4,J,nt,nph); v=L.sm(prof,a0,True)[-1]; c=np.zeros(S.nb); c[S.mm==4]=v/abs(v).max()*amp; a=a0
    k0=np.argmax(abs(c)); 
    for it in range(4):
        t=time.time(); E,K,Ea,V0,mc=S.res(prof,c,a); R=S.P@(E/be); Jm=np.zeros((S.nb+1,)*2); Jm[:-1,:-1]=S.P@(K/be[:,None]); Jm[:-1,-1]=S.P@(Ea/be); Jm[-1,k0]=1
        print("it",it,"max|E/V|=%.2e |R|=%.2e mincurv=%.4f a=%.10f"%(abs(E/V0).max(),abs(R).max(),mc,a),flush=True)
        # scale the a-column
        sc=np.ones(S.nb+1); sc[-1]=1/max(abs(Jm[:,-1]).max(),1e-300); d=np.linalg.solve(Jm*sc,np.append(R,0))*sc
        c=c-d[:-1]; a-=d[-1]; print("   step c %.1e a %.1e"%(abs(d[:-1]).max(),abs(d[-1])),"by mode",{m:"%.1e"%abs(c[S.mm==m]).max() for m in S.modes},"tail %.1e"%max(abs(c[(S.ell>Lm-4)])),"%.0fs"%(time.time()-t),flush=True)
        np.savez("pair_%d_%d.npz"%(Lm,M),c=c,a=a,mm=S.mm,ell=S.ell)
        if abs(d[:-1]).max()<1e-10*1: break
