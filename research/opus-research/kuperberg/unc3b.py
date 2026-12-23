from unc3 import *
D=None
def setm(m,g=2.0):
    global D,T
    d,T=mesh(m); 
    # graded towards the sides of the simplex
    e=(d+0.02/m)**g; D=e
def quant(A,p,r):
    A=np.abs(A)+1e-9
    x,y=neck(D,A,p,r); sc=(A**(r/p)).sum(0)**(1/r); x=x*sc;y=y/sc; s=x*y
    out=[]
    z=[x,y]
    def frm(a,b):
        a=a[T];b=b[T]; return .5*((a[:,1]-a[:,0])*(b[:,2]-b[:,0])-(a[:,2]-a[:,0])*(b[:,1]-b[:,0]))
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        t={}
        for a in (0,1):
            for b in (0,1):
                f=frm(z[a][:,j],z[b][:,k]); t[a,b]=(f.sum(),s[:,i][T].mean(1)@f,x[:,i][T].mean(1)@f,y[:,i][T].mean(1)@f)
        q=lambda a,b:a[1]*b[0]+a[0]*b[1]-a[2]*b[3]-a[3]*b[2]
        out.append((t[0,0][1]/t[0,0][0]+t[1,1][1]/t[1,1][0], t[0,1][1]/t[0,1][0]+t[1,0][1]/t[1,0][0], q(t[0,0],t[1,1]),q(t[0,1],t[1,0])))
    return np.array(out)
if __name__=="__main__":
    setm(40); rng=np.random.default_rng(3)
    print(quant(np.eye(3),2,2)); print(quant(np.eye(3),12,12)); print(quant(np.eye(3),1.08,1.08))
    objs={'max j0+j12':lambda q:q[:,0].max(),'max j1+j2':lambda q:q[:,1].max(),'min Qa':lambda q:-q[:,2].min(),'min Qb':lambda q:-q[:,3].min(),'min Q':lambda q:-(q[:,2]+q[:,3]).min()}
    import warnings; warnings.filterwarnings('ignore')
    for name,o in objs.items():
        for tr in range(5):
            k=rng.integers(3,7); A=rng.random((k,3))**4; lp,lr=rng.random(2)*1.5; 
            f=lambda A,lp,lr:(lambda v:-9 if not np.isfinite(v) else v)(o(quant(A,1.05+min(np.exp(lp)-1,12),1.05+min(np.exp(lr)-1,12))))
            b=f(A,lp,lr); st=.5
            for it in range(500):
                A2=np.abs(A*np.exp(st*rng.normal(size=A.shape))+st*.05*rng.normal(size=A.shape)); a,c=abs(lp+st*rng.normal()),abs(lr+st*rng.normal())
                v=f(A2,a,c)
                if v>b: A,lp,lr,b=A2,a,c,v; st*=1.15
                else: st*=.98
            print(name,b,"p,r",1.05+min(np.exp(lp)-1,12),1.05+min(np.exp(lr)-1,12),np.round(A/A.max(),3).tolist())
