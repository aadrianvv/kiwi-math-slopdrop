"""Independent numerical referee checks (floating point) for hutchmunch2/PROOF.md.
Shares no code with the author's check.py.  Usage: nice python3 referee_check.py"""
import numpy as np, networkx as nx, itertools, sys
from networkx.generators.atlas import graph_atlas_g
from scipy.optimize import linprog
from math import sqrt, exp, log
rng=np.random.default_rng(1)
TOL=1e-7
def W1(mu,nu,d,plan=False):
    I=np.flatnonzero(mu>0);K=np.flatnonzero(nu>0);a,b=len(I),len(K)
    A=np.zeros((a+b,a*b))
    for i in range(a):A[i,i*b:(i+1)*b]=1
    for j in range(b):A[a+j,j::b]=1
    r=linprog(d[np.ix_(I,K)].ravel(),A_eq=A,b_eq=np.r_[mu[I],nu[K]],method='highs')
    assert r.status==0
    if plan:return r.fun,I,K,np.clip(r.x,0,None).reshape(a,b)
    return r.fun
class Gr:
    def __init__(s,G):
        G=nx.convert_node_labels_to_integers(G);s.n=len(G);s.E=list(G.edges)
        s.A=nx.to_numpy_array(G,weight=None);s.pi=s.A.sum(1);s.Q=s.A/s.pi[:,None]
        s.J=.75*np.eye(s.n)+.25*s.Q;s.P=.5*(np.eye(s.n)+s.Q)
        d=np.full((s.n,s.n),np.inf)
        for x,l in nx.all_pairs_shortest_path_length(G):
            for y,v in l.items():d[x,y]=v
        s.d=d;s.D=max(2,int(s.pi.max()))
    def maxW(s):return max(W1(s.P[x],s.P[y],s.d) for x,y in s.E)

# ---------- family of graphs --------------------------------------------------
def gen():
    out={}
    out['path40']=nx.path_graph(40);out['cycle31']=nx.cycle_graph(31)
    out['torus7x8']=nx.cartesian_product(nx.cycle_graph(7),nx.cycle_graph(8))
    out['cube6']=nx.hypercube_graph(6)
    out['Z40{1,2,5}']=nx.circulant_graph(40,[1,2,5])
    out['Z60{1,2}']=nx.circulant_graph(60,[1,2])
    out['K5xC9']=nx.cartesian_product(nx.complete_graph(5),nx.cycle_graph(9))
    out['strip30']=nx.power(nx.path_graph(30),2)
    out['pathpow3']=nx.power(nx.path_graph(40),3)
    out['grid10x5']=nx.grid_2d_graph(10,5)
    out['S4 transp.']=perm(4)
    return out
def perm(k):
    G=nx.Graph()
    for p in itertools.permutations(range(k)):
        for i,j in itertools.combinations(range(k),2):
            q=list(p);q[i],q[j]=q[j],q[i];G.add_edge(p,tuple(q))
    return G
def atlas():
    """every connected graph on 3..7 vertices with W1<=1 on all edges, plus products of irregular ones"""
    keep=[]
    for G in graph_atlas_g():
        if len(G)>=3 and nx.is_connected(G):
            g=Gr(G)
            if all(W1(g.P[x],g.P[y],g.d)<=1+1e-9 for x,y in g.E):keep.append(G)
    return keep

# ---------- checks ------------------------------------------------------------
def pair_chain(g):
    """the coupling of Lemma 1 built explicitly on ordered pairs; returns kernel killed at meeting"""
    n=g.n;K=np.zeros((n*n,n*n));mind=1
    for x in range(n):
        for y in range(n):
            if x==y:continue
            r=g.d[x,y];c,I,L,th=W1(g.J[x],g.J[y],g.d,True)
            assert c<=r+TOL
            ym=next(z for z in np.flatnonzero(g.A[y]) if g.d[x,z]==r-1)
            I=list(I);L=list(L);ix=I.index(x);iy=L.index(y);im=L.index(ym)
            assert th[ix,iy]>=.5-TOL
            for i in range(len(I)):
                if i!=ix and th[i,im]>0:
                    m=th[i,im];th[i,im]-=m;th[ix,iy]-=m;th[ix,im]+=m;th[i,iy]+=m
            assert th.min()>-TOL and abs(th.sum(1)-g.J[x][I]).max()<TOL and abs(th.sum(0)-g.J[y][L]).max()<TOL
            dd=g.d[np.ix_(I,L)]
            assert (th*dd).sum()<=r+TOL,'supermartingale'
            assert abs(dd-r).max()<=2
            down=th[dd==r-1].sum();mind=min(mind,down*4*g.D);assert down>=1/(4*g.D)-TOL
            for a,i in enumerate(I):
                for b,j in enumerate(L):
                    if i!=j:K[x*n+y,i*n+j]+=max(th[a,b],0)
    return K,mind
def lemma1_2(name,g,T=64):
    n=g.n;K,m=pair_chain(g);dist=g.d.ravel();surv=np.ones(n*n);surv[::n+1]=0
    w1=0;S={0:surv.copy()}
    for t in range(1,T+1):
        surv=K@surv;S[t]=surv
        ok=dist>0;w1=max(w1,(surv[ok]*sqrt(t)/(12*sqrt(g.D)*dist[ok])).max())
    assert w1<=1
    # dyadic block inequality of Lemma 2 for the actual chain, normalised by r^{q/2}/sqrt t,
    # and its three ingredients
    Jp=[np.eye(n)]
    for _ in range(T):Jp.append(Jp[-1]@g.J)
    starts=[x*n+y for x,y in g.E]+[y*n+x for x,y in g.E]
    B=12*sqrt(g.D);sup=[0,0,0]
    Kp=[np.eye(n*n)];blk=0;r=1;Kr={1:K}
    while 2*r<=T//2:Kr[2*r]=Kr[r]@Kr[r];r*=2
    for r in [k for k in Kr if 2*k<=T//2]:
        second=Kr[r]@(dist**2);assert (second<=dist**2+4*r+TOL).all()
        for f in (g.d[0],g.d[n//2],rng.permutation(n)):
            if f is not g.d[0]:f=np.min(f[None,:]+g.d,axis=1) # 1-Lipschitz envelope
            Nr=np.repeat(Jp[T-r]@f,n);N2=np.repeat(Jp[T-2*r]@f,n)
            for q in (1,2,3):
                cq=2*q*(8)**q*exp(0)*float(np.prod(np.arange(1,q)) if q>1 else 1) # E|M|^{2q}<=2q 8^q (q-1)! r^q
                inc=(Kr[r]*np.abs(N2[None,:]-Nr[:,None])**q)@S[T-2*r]
                lhs=(Kr[r]@inc)[starts].max()
                rhs=sqrt(2)*B/sqrt(T)*sqrt(cq)*r**(q/2)*(1+2*B)
                blk=max(blk,lhs/rhs)
    assert blk<=1
    return m,w1,blk
# ratios are recorded only where the right side exceeds 1e-4: near stationarity both sides are rounding noise
def analytic(name,g,T=300,kmax=4):
    n,pi,D=g.n,g.pi,g.D;Jt=np.eye(n);u=[g.d**k for k in range(kmax+1)]
    E=np.array([(x,y) for x,y in g.E]+[(y,x) for x,y in g.E]);z,zp=E[:,0],E[:,1]
    w=dict(l4=0,l3=0,m1=0,l2=0,mom=0,l4W=0,trans=0,D=0)
    S=[(pi[:,None]*Jt*u[k]).sum(1) for k in range(kmax+1)]
    balls=[np.flatnonzero(g.d[0]<=r) for r in range(1,int(g.d[0].max())+1)]
    lips=[g.d[i] for i in rng.choice(n,min(n,4),False)]
    for _ in range(3):
        f=rng.normal(size=n)*3;lips.append(np.min(f[None]+g.d,axis=1))
    reg=(pi.max()==pi.min())
    for t in range(T+1):
        J1=Jt@g.J;S1=[(pi[:,None]*J1*u[k]).sum(1) for k in range(kmax+1)]
        a=(Jt*g.d).sum(1);assert abs(pi[:,None]*Jt-(pi[:,None]*Jt).T).max()<1e-10
        p=Jt/pi[None]
        dif=np.abs(p[:,z]-p[:,zp])*pi[:,None]             # y x oriented edges
        for k in range(1,kmax+1):
            Phi=np.zeros(n);np.add.at(Phi,z,(dif*(g.d[:,z]+1)**(k-1)).sum(0))
            lhs=(S1[k]-S[k]).sum();rhs=k/8*Phi.sum();assert lhs<=rhs+1e-9*max(1,rhs)
            if rhs>1e-4:w['l4']=max(w['l4'],lhs/rhs)
            for W in balls:
                Wp=(g.d[W].min(0)<=t+1);l=(S1[k]-S[k])[W].sum();r=k/8*Phi[Wp].sum();assert l<=r+1e-9*max(1,r)
                if r>1e-4:w['l4W']=max(w['l4W'],l/r)
            if t and k==1:w['l3']=max(w['l3'],(Phi/(24*sqrt(D/t)*pi)).max())
        # increment with cut-off s used in Theorem D
        if t:
            for W in balls:
                for s in (1,2,4):
                    dW=g.d[W].min(0);Phi=np.zeros(n);np.add.at(Phi,z,dif.sum(0))
                    tail=.25*(pi[:,None]*Jt*(g.d>=s))[W].sum()
                    assert (S1[1]-S[1])[W].sum()<=Phi[dW<=s+1].sum()/8+tail+1e-9
            m1=pi@a/pi.sum();w['m1']=max(w['m1'],m1/(.25+6*sqrt(D*t)))
            for f in lips:
                m=Jt@f;dd=np.abs(Jt[z]-Jt[zp])
                for q in (1,2,3):
                    w['l2']=max(w['l2'],((dd*np.abs(f[None]-m[z][:,None])**q).sum(1)).max()/t**((q-1)/2))
            sec=S[2]/pi
            assert (sec-a**2<=t/4+1e-9).all()
            if reg and np.ptp(a)<1e-9:w['trans']=max(w['trans'],sec.max()/(40*D*t),a.max()/(6.25*sqrt(D*t)))
            for k in (1,2,3,4):w['mom']=max(w['mom'],(S[k].sum()/pi.sum())/t**(k/2))
        Jt=J1;S=S1
    return w
def lemma5(g):
    """exact joint chain of Lemma 5 (absorbed at meeting); needs small n"""
    K,_=pair_chain(g);n=g.n;worst=[0,0]
    for R in (1,2):
        for t in (12*R,24*R,48*R):
            de=12*R/t;M=(1-de)*K;
            for x in range(n):
                for y in range(n):
                    if x==y:continue
                    ym=next(v for v in np.flatnonzero(g.A[y]) if g.d[x,v]==g.d[x,y]-1)
                    for xx in np.flatnonzero(g.J[x]):
                        if xx!=ym:M[x*n+y,xx*n+ym]+=de*g.J[x,xx]
            s=(g.d.ravel()>0).astype(float)
            for _ in range(t):s=M@s
            near=(g.d.ravel()>0)&(g.d.ravel()<=2*R);worst[0]=max(worst[0],s[near].max()/(2/9));assert worst[0]<=1+1e-9
            Jt=np.linalg.matrix_power(g.J,t);a=(Jt*g.d).sum(1)
            for o in range(n):
                if a[o]<=R/4:
                    B=g.d[o]<=R;b2=g.d[o]<=2*R
                    lo=Jt[b2][:,B].sum(1).min();assert lo>=.25*exp(-576*g.D*R*R/t)
                    assert g.pi[b2].sum()*lo<=g.pi[B].sum()+1e-9
    return worst[0]

def long():
    '''Lemma 2 and the pointwise displacement at large t, sparse; includes irregular graphs and boundary starts'''
    import scipy.sparse as sp
    cases={'half strip end':(nx.power(nx.path_graph(1200),2),0,1),'half strip mid':(nx.power(nx.path_graph(1200),2),600,601),
           'quadrant corner':(nx.grid_2d_graph(130,130),0,1),'quadrant side':(nx.grid_2d_graph(130,130),65,66)}
    for k,(G,x,y) in cases.items():
        G=nx.convert_node_labels_to_integers(G);A=nx.to_scipy_sparse_array(G,format='csr',dtype=float);pi=np.asarray(A.sum(0)).ravel()
        n=len(G);d=np.array([v for _,v in sorted(nx.single_source_shortest_path_length(G,x).items())],float);e=np.array([v for _,v in sorted(nx.single_source_shortest_path_length(G,n//2).items())],float)
        a=np.zeros(n);b=np.zeros(n);a[x]=1;b[y]=1;row=[]
        for t in range(1,2049):
            a=.75*a+.25*(A@(a/pi));b=.75*b+.25*(A@(b/pi))
            if t in (8,128,512,2048):
                row.append([t]+[float('%.3g'%max((abs(a-b)*abs(g-a@g)**q).sum()/t**((q-1)/2) for g in (d,e))) for q in (1,2,3,4)]+[float('%.3g'%(a@d**2/t))])
        print('  long',k,'[t, Lemma 2 q=1..4 normalised, E d^2/t]:',row)

if __name__=='__main__':
    fam=gen()
    print('max W1 over edges (must be 1)');
    gs={k:Gr(G) for k,G in fam.items()}
    for k,g in gs.items():
        m=g.maxW();print(f'  {k:12s} n={g.n} D={g.D} {m:.6f}');assert m<=1+TOL
    at=atlas();irr=[G for G in at if len(set(dict(G.degree).values()))>1]
    print('atlas graphs 3..7 vertices with nonnegative curvature:',len(at),'irregular:',len(irr))
    prods={}
    for i in rng.choice(len(irr),12,False):
        G=nx.cartesian_product(irr[i],nx.path_graph(5));g=Gr(G);m=g.maxW()
        if m<=1+TOL:prods[f'atlas{i}xP5']=g
    print('irregular products kept:',len(prods),'of 12')
    print('Lemma 1 (explicit coupling): min 4D*P(down), sup ratio to 12 sqrt(D/t) d ; Lemma 2 block ratio')
    small={k:g for k,g in gs.items() if g.n<=31}
    for k,g in small.items():print(' ',k,[float('%.4g'%v) for v in lemma1_2(k,g)])
    r=[lemma1_2('',Gr(G),32) for G in at];print('  all atlas graphs: min down %.3f max ratio %.3f max block %.4f'%(min(a[0] for a in r),max(a[1] for a in r),max(a[2] for a in r)))
    print('Lemma 5 coupling: worst P(tau>t)/(2/9):','%.3f'%max(lemma5(Gr(G)) for G in at if len(G)<=6),'atlas;','%.3f'%lemma5(Gr(nx.path_graph(16))),'path16;','%.3f'%lemma5(Gr(nx.power(nx.path_graph(16),2))),'strip16')
    print('Lemmas 2,3,4, moments (ratios; those with explicit constant must be <=1)')
    for k,g in {**gs,**prods}.items():
        w=analytic(k,g);print(' ',k.ljust(13),{a:float('%.3g'%b) for a,b in w.items() if a!='D'})
        assert max(w['l4'],w['l3'],w['m1'],w['trans'],w['l4W'])<=1+1e-6  # equality occurs on the hypercube: see exact_exchange.py
    ws=[analytic('',Gr(G),T=60) for G in at]
    print('  atlas max   ',{a:float('%.3g'%max(w[a] for w in ws)) for a in ws[0] if a!='D'})
    long()
    print('ALL REFEREE CHECKS PASSED')
