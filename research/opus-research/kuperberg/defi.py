from sect2 import *
def quants(V):
    U=unc(np.array(V,float)); A=wt(np.vstack([U,-U])); 
    P=mom(U)[2]; T=[]
    X=np.vstack([U,-U]); a,Am,y=__import__('n3').data(X); b,Bm,_=__import__('n3').data(wt(X)[0])
    M=[Am[i,i]*Bm[i,i]/64 for i in range(3)]
    PD=[]
    for p in perm:
        q=mom(section(U[:,p])); PD.append((q[2]/16,q[4]/32))
    P_=np.array(PD); lhs=a*b/64+sum(M); rhs=(4/9)*P_[:,0].sum()+P_[:,1].sum()/3
    return a*b/64,M,P_[:,0],P_[:,1],rhs-lhs
np.set_printoptions(precision=5,suppress=True)
if __name__=="__main__":
    for V in ([[1,1,0],[0,0,1]],[[1,1,0],[.5,0,1]],[[1,1,0],[.2,0,1]],[[1,1,0],[.5,.5,1]],[[1,1,0],[.3,.7,1]],[[1,1,0],[1,0,1]],[[1,1,0],[.5,1,1]],[[1,.5,0],[0,1,0],[0,0,1]],[[1,.5,1],[.5,1,1]],[[1,0,0],[0,1,0],[0,0,1],[.6,.6,.6]],[[1,1,0],[0,1,1],[1,0,1]],[[1,.5,0],[0,1,.5],[.5,0,1]]):
        q=quants(V); print(V,"aa°=%.5f"%q[0],"MM",np.array(q[1]),"P",q[2],"D",q[3],"DEF %.6f"%q[4])
