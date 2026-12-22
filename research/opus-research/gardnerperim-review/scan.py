from lin import *
def mupoly(co):
    """q polynomial in T=t^2 with q+q_ww = sum co_k T^k; normalised q(0)=1"""
    K=len(co)-1;a=[L(0)]*(K+2)
    for k in range(K,-1,-1): a[k]=(L(co[k])-(2*k+2)*(2*k+1)*a[k+1])/(1-4*k*k)
    a=np.array(a[:K+1]);a=a/a[0]
    def f(t):
        T=t*t;q=np.zeros_like(T);q1=q.copy();q2=q.copy()
        for k in range(K,-1,-1): q=q*T+a[k]
        for k in range(K,0,-1): q1=q1*T+2*k*a[k]
        for k in range(K,0,-1): q2=q2*T+2*k*(2*k-1)*a[k]
        return q,q1*t,q2
    return f
def fam(m0,p): return mupoly([m0]+[0]*(p-1)+[1])
if __name__=="__main__":
    for p in (2,3,4,6):
        for m0 in (.003,.01,.03,.1):
            o=[]
            for a in (4,6,8,10,13,17):
                sg,sm,_=small(matrix(fam(m0,p),a,4,60 if a<11 else 90,240,max(120,18*a)));o.append("%+.1e"%(sg*float(sm)))
            print(p,m0,*o,flush=True)
