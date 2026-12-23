# unconditional bodies in R^3: total=Sum_I M_I M_{I^c}, B_i, Q_i=B_i-total
import numpy as np
def mesh(m):
    P=[];idx={}
    for i in range(m+1):
        for j in range(m+1-i):
            idx[i,j]=len(P); P.append((i,j,m-i-j))
    T=[]
    for i in range(m):
        for j in range(m-i):
            T.append((idx[i,j],idx[i+1,j],idx[i,j+1]))
            if i+j<m-1: T.append((idx[i+1,j],idx[i+1,j+1],idx[i,j+1]))
    return np.array(P,float)/m,np.array(T)
def neck(d,A,p,r):
    # norm ( sum_j (a_j . x^p)^(r/p) )^(1/r); d direction>=0
    u=d**p; g=u@A.T; N=(g**(r/p)).sum(1)**(1/r)
    x=d/N[:,None]; g=(x**p)@A.T
    y=(g**(r/p-1))@A*x**(p-1)
    s=(x*y).sum(1); return x,y/s[:,None]
def an(A,p,r,m=60,ex=1.0):
    d,T=mesh(m); 
    d=d**ex
    x,y=neck(d,A,p,r)
    # normalise so that e_i on boundary
    sc=np.array([ (A[:,i]**(r/p)).sum()**(1/r) for i in range(3)]); x=x*sc; y=y/sc
    def frm(a,b): # triangle integral of da^db
        a=a[T];b=b[T]; return .5*((a[:,1]-a[:,0])*(b[:,2]-b[:,0])-(a[:,2]-a[:,0])*(b[:,1]-b[:,0]))
    res=[]
    z=[x,y]
    s=x*y; 
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        tot=0;B=0; neg=0
        for a in(0,1):
            for b in (0,1):
                f=frm(z[a][:,j],z[b][:,k]); g=frm(z[1-a][:,j],z[1-b][:,k])
                xi=x[:,i][T].mean(1); yi=y[:,i][T].mean(1); si=s[:,i][T].mean(1)
                tot+=(xi@f)*(yi@g)+(yi@f)*(xi@g)
                B+=(si@f)*g.sum()+f.sum()*(si@g); neg+=np.abs(f[f*np.sign(f.sum())<0]).sum()
        res.append((tot,B,B-tot,neg))
    return res
if __name__=="__main__":
    print("ball",an(np.eye(3),2,2)[0], 8*(np.pi/6)**2, np.pi**2/4)
    print("~cube",an(np.eye(3),30,30,60)[0]); print("p=1.05",an(np.eye(3),1.05,1.05,60)[0])
    rng=np.random.default_rng(0)
    worst=[9,9];mx=[0,0]
    for t in range(400):
        k=rng.integers(3,7); A=rng.random((k,3))**rng.choice([1,3,6]); A=np.vstack([A,1e-3*np.eye(3)])
        p=rng.choice([1.1,1.5,2,4]); r=rng.choice([1.2,2,5,12]); 
        R=an(A,p,r,40)
        tot=R[0][0]; Bs=[q[1] for q in R]; Q=[q[2] for q in R]
        worst[0]=min(worst[0],min(Q)); worst[1]=min(worst[1],max(Q)); mx[0]=max(mx[0],max(Bs)); mx[1]=max(mx[1],tot)
        if t%50==0: print(t,p,r,tot,Bs,Q,[q[3] for q in R])
    print("min Q",worst,"max B, max tot",mx,"target",10/3)
