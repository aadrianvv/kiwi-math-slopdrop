"""Independent referee check (does not use drnovsek/verify.py).
All arithmetic: ball arithmetic (python-flint arb), so sign and norm claims are rigorous up to
the stated treatment of zero-containing balls (reported)."""
import flint, math, sys, time
from flint import arb, arb_mat, fmpq, ctx
import numpy as np
ctx.prec=700
PHI=576; S=96
# series coefficients of h=(s-sqrt(s^2-4t))/2 through h = (t+h^2)/s, independent of the Catalan formula
N=900
def coeffs(N):
    # scaled g_k = h_k*PHI^k; recurrence s*h_k = [k==1] + sum_{i+j=k} h_i h_j
    g=[arb(0)]*(N+1)
    g[1]=arb(PHI)/S
    for k in range(2,N+1):
        t=arb(0)
        for i in range(1,k): t+=g[i]*g[k-i]
        g[k]=t/S
    return g
def zeros(n,m): return arb_mat(n,m,[arb(0)]*(n*m))
def eye(n): return arb_mat(n,n,[arb(1 if i==j else 0) for i in range(n) for j in range(n)])
def mk(n,m,f): return arb_mat(n,m,[f(i,j) for i in range(n) for j in range(m)])
def ninf(X):
    return max(float(sum((abs(X[i,j]) for j in range(X.ncols())),arb(0)).upper()) for i in range(X.nrows()))
def n1(X): return ninf(X.transpose())
def tofl(X): return np.array([[float(X[i,j].mid()) for j in range(X.ncols())] for i in range(X.nrows())])
def n2(X): return float(np.linalg.norm(tofl(X),2))
def psi(X):
    """h(PHI X) by Paterson-Stockmeyer; tail bounded by sum g_k ||X||^k for k>N, added as error."""
    n=X.nrows(); r=min(ninf(X),n1(X)); r=max(ninf(X),0)
    assert r*PHI < 2304
    q=r/4.0
    # choose K with q^K tiny ( g_k r^k <= 48*(r/4)^k as sum g_k 4^k = 48 )
    K=N if q>0.0 else 1
    if q>0: K=min(N,int(math.ceil(DIG*math.log(10)/-math.log(q)))+2)
    b=max(1,int(math.sqrt(K)))
    pw=[eye(n)]
    for _ in range(b): pw.append(pw[-1]*X)
    R=zeros(n,n); m=K//b
    for j in range(m,-1,-1):
        Bk=zeros(n,n)
        for i in range(b):
            k=j*b+i
            if 1<=k<=N and k<=(m+1)*b: Bk=Bk+pw[i]*GK[k]
        R=R*pw[b]+Bk
    tail=48*q**((m+1)*b)/(1-q) if q>0 else 0.0
    tail=min(tail,1.0)
    return R,tail
def solve(v,log):
    n=len(v)+1
    if n==1: return zeros(1,1),zeros(1,1)
    if n%2==1:
        A,B=solve(list(v)+[v[-1]],log)
        return (mk(n,n,lambda i,j:A[i,j]),mk(n,n,lambda i,j:B[i,j]))
    m=n//2
    A1,B1=solve([v[2*k]*v[2*k+1] for k in range(m-1)],log)
    P=A1*arb(152); Q=B1/arb(152)
    T=Q+P/arb(PHI)
    h,t1=psi(P/arb(PHI))
    y=[v[2*k] for k in range(m)]
    com=h*T-T*h
    I=eye(m)
    def blk(HH,HL,LH,LL):
        d={(0,0):HH,(0,1):HL,(1,0):LH,(1,1):LL}
        return mk(n,n,lambda i,j:d[(i%2,j%2)][i//2,j//2])
    A=blk(I+T,zeros(m,m),mk(m,m,lambda i,j:com[i,j]/y[i]),mk(m,m,lambda i,j:T[i,j]*y[j]/y[i]))
    B0=blk(I*arb(S)-h,mk(m,m,lambda i,j:y[i] if i==j else arb(0)),zeros(m,m),mk(m,m,lambda i,j:h[i,j]*y[j]/y[i]))
    ps,t2=psi(A)
    log.append((n,ninf(P),ninf(mk(m,m,lambda i,j:com[i,j]/y[i])),t1,t2))
    return A,B0+ps
def check(A,B,v,name):
    n=A.nrows(); E=A*B-B*A
    err=max(float(abs(E[i,j]-(v[i] if j==i+1 else arb(0))).upper()) for i in range(n) for j in range(n))
    low=low2=0.0; tri=True; neg=0; mn=1.0
    for X in (A,B):
        for i in range(n):
            for j in range(n):
                x=X[i,j]; u=float(x.upper()); l=float(x.lower())
                if u< 0: neg+=1
                low=min(low,l)
                if j<i and float(abs(x).upper())>1e-100: tri=False
    print(f"{name:14s} n={n:4d} err={err:.1e} certified-negative={neg} lowest lower bound={low:.1e} triangular={tri} "
          f"A(1,2,inf)={n1(A):.4f},{n2(A):.4f},{ninf(A):.4f} B={n1(B):.3f},{n2(B):.3f},{ninf(B):.3f}",flush=True)
    return err
GK=coeffs(900)
def setprec(bits,terms,digits):
    global GK,N,DIG
    ctx.prec=bits; N=terms; DIG=digits
    # ratio h_{k+1}/h_k = 2(2k-1)/((k+1) s^2) * ... cross-checked against the quadratic recurrence
    g=[arb(0),arb(PHI)/S]
    for k in range(1,N): g.append(g[-1]*arb(fmpq(2*(2*k-1)*PHI,(k+1)*S*S)))
    for k in range(1,min(900,N)+1): assert g[k].overlaps(GK[k]) and g[k]>0
    GK=g
DIG=170
W={'const':lambda i:arb(1),'1/sqrt':lambda i:1/arb(i+1).sqrt(),'1/log':lambda i:arb(3).log()/arb(i+3).log(),
 '1/loglog':lambda i:arb(17).log().log()/arb(i+17).log().log(),
 'stretches':lambda i:arb(1) if i<20 else (arb(1)/7 if i<71 else arb(1)/1000),
 'geometric':lambda i:arb(fmpq(1,3))**i,'cliff':lambda i:arb(1) if i<31 else arb(10)**(-40)}
def part1():
    for name,f in W.items():
        if name in ('geometric','cliff'): continue
        for n in ((2,3,7,31,64,128) if name in('const','1/log','stretches') else (2,5,33,64)):
            log=[]; v=[f(i) for i in range(n-1)]
            t=time.time(); A,B=solve(v,log); check(A,B,v,name)
            if n>=64: print("    levels (size,||P||inf,||(L,H)||inf,tails):",[(a,round(b,2),round(c,5),f'{d:.0e}',f'{e:.0e}') for a,b,c,d,e in log],round(time.time()-t,1),'s')
def assemble(w,lens,tailsum,name):
    """w: 1-based weight fn. tailsum(kmax): exact sum of W_j for j>kmax."""
    idx=1; bl=[]
    for L in lens:
        I=list(range(idx,idx+L)); bl.append((I,idx+L,idx+L+1)); idx+=L+2
    NN=idx-1; K=len(bl)
    Wk=[w(1)]+[w(bl[k-1][2]) for k in range(1,K)]
    t=[None]*K; acc=tailsum
    for k in range(K-1,-1,-1): acc=acc+Wk[k]; t[k]=510*acc
    A=[[arb(0)]*NN for _ in range(NN)]; B=[[arb(0)]*NN for _ in range(NN)]
    bn=[]
    for k,(I,x,yy) in enumerate(bl):
        L=len(I); log=[]
        a,b=solve([w(j)/Wk[k] for j in I[:-1]],log)
        a=a*(152*Wk[k]); b=b/arb(152)
        e=mk(L,1,lambda i,j:arb(1 if i==L-1 else 0))
        m=(eye(L)*2-b).solve(e)*w(I[-1])
        al=t[k]+Wk[k]
        AG=mk(L+1,L+1,lambda i,j:a[i,j] if i<L and j<L else(m[i,0] if i<L else (al if j==L else arb(0))))
        nx=w(x)/Wk[k]; nI=(eye(L)*t[k]-a).solve(m)*nx
        G=I+[x]
        for i in range(L+1):
            for j in range(L+1): A[G[i]-1][G[j]-1]=AG[i,j]
        for i in range(L):
            for j in range(L): B[I[i]-1][I[j]-1]=b[i,j]
            B[I[i]-1][yy-1]=nI[i,0]
        B[x-1][x-1]=arb(2); B[x-1][yy-1]=nx; A[yy-1][yy-1]=t[k]
        rn=0
        if k>0:
            M=(eye(L+1)*t[k-1]-AG).transpose()
            r=M.solve(mk(L+1,1,lambda i,j:w(bl[k-1][2]) if i==0 else arb(0)))
            for j in range(L+1): B[bl[k-1][2]-1][G[j]-1]=r[j,0]
            rn=ninf(r.transpose()); rn=max(rn,n1(r.transpose()))
        bn.append((L,float(Wk[k].mid()),max(ninf(AG),n1(AG)),float(t[k].mid()),max(ninf(nI),n1(nI)),rn))
    Am=arb_mat(A);Bm=arb_mat(B)
    check(Am,Bm,[w(i+1) for i in range(NN-1)],'ASM '+name)
    for z in bn: print("    |I|=%d W=%.2e ||A_G||(max 1,inf)=%.3e t=%.3e ||n_I||=%.2e ||r||=%.2e"%z)
def part2():
    # weights 100^{-stage}, long constant stretches; stage changes exactly at y_k
    lens=[5,16,1,9,1]
    ends=[];i=1
    for L in lens: i+=L+2; ends.append(i-1)   # y_k
    def w(j):
        s=sum(1 for e in ends if j>=e); return arb(100)**(-s)
    # beyond the truncation W continues 100^{-5},100^{-6}...
    assemble(w,lens,arb(100)**(-5)/(1-arb(1)/100),'steps')
    # strictly decreasing, w_j=2^{-j}
    w2=lambda j:arb(2)**(-j)
    lens=[4,6,8,10,1,1]; y=[];i=1
    for L in lens: i+=L+2; y.append(i-1)
    # further blocks all of length 1: y_{k+1}=y_k+3, W_{k+1}=w(y_k)
    assemble(w2,lens,w2(y[-1])/(1-arb(1)/8),'2^-j')
    # super fast decay 1/j!
    assemble(lambda j:1/arb(math.factorial(j)),[3,7,1,12],arb(10)**(-30),'1/j!')
if __name__=='__main__':
    if sys.argv[1]=='1': part1()
    elif sys.argv[1]=='diag':   # geometric weights at low and high precision
        for b,t,d in ((700,900,170),(1400,1700,340),(5000,6000,1200)):
            setprec(b,t,d); f=W['geometric']; v=[f(i) for i in range(32)]; log=[]
            try: A,B=solve(v,log); check(A,B,v,f'geom@{b}')
            except AssertionError: print('precision',b,'bits: norm assertion failed; levels done',log)
    else:
        setprec(5000,6000,1200)
        for nm in ('geometric','cliff'):
            f=W[nm]
            for n in (33,64) if nm=='cliff' else (33,): 
                v=[f(i) for i in range(n-1)]; A,B=solve(v,[]); check(A,B,v,nm)
        part2()
