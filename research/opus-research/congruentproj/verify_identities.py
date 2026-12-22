"""Exact symbolic checks of the identities used in PROOF.md (sections 1, 3, 4).
Coordinates: u=u(th,ph) on S^2, frame e1=d_th u, e2=d_ph u/sin th.  A weight-m quantity h(th,ph) has
 D_{+-} h = h_th +- (i/sin th) h_ph +- m cot(th) h ;   D_+ has weight m-1, D_- has weight m+1."""
import sympy as sp
th,ph,t=sp.symbols('th ph t',real=True); I=sp.I
def Dp(h,m): return sp.diff(h,th)+I/sp.sin(th)*sp.diff(h,ph)+m*sp.cot(th)*h
def Dm(h,m): return sp.diff(h,th)-I/sp.sin(th)*sp.diff(h,ph)-m*sp.cot(th)*h
# 1. D_+F_m = D_-F_{m-2} for explicit polynomials f, and the direct formula (frames really behave as claimed)
e1=sp.Matrix([sp.cos(th)*sp.cos(ph),sp.cos(th)*sp.sin(ph),-sp.sin(th)]); e2=sp.Matrix([-sp.sin(ph),sp.cos(ph),0])
u=sp.Matrix([sp.sin(th)*sp.cos(ph),sp.sin(th)*sp.sin(ph),sp.cos(th)])
assert sp.simplify(e1.cross(e2)-u)==sp.zeros(3,1)
E=sp.symbols('E')                      # E=exp(it)
def F(poly,m):
    v=e1*(E+1/E)/2+e2*(E-1/E)/(2*I)
    p=sp.expand(sp.expand(poly(*v))*E**20)
    return p.coeff(E,20+m)
polys=[lambda x,y,z:x**5-2*x*y*z+3*y**2*z**3+z, lambda x,y,z:x**7+y**3*z**4+x*y**2-5*z**5*x**2+x**2*y*z+z**6]
for P in polys:
    fs={m:F(P,m) for m in range(0,8)}
    pt=[{th:sp.Rational(a,10),ph:sp.Rational(b,10)} for a,b in((7,3),(13,22))]
    for m in range(2,8):
        for q in pt:
            assert abs(sp.N((Dp(fs[m],m)-Dm(fs[m-2],m-2)).subs(q),40))<1e-30
            assert abs(sp.N((Dm(Dp(fs[m],m),m-1)-Dp(Dm(fs[m],m),m+1)+2*m*fs[m]).subs(q),40))<1e-30
print("1. D_+F_m=D_-F_{m-2} and [D_-,D_+]=-2m on sample polynomials: ok")
# 2. commutator for a generic weight-m function
m=sp.symbols('m'); h=sp.Function('h')(th,ph)
assert sp.simplify(Dm(Dp(h,m),m-1)-Dp(Dm(h,m),m+1)+2*m*h)==0
print("2. generic commutator: ok")
# 3. three-term recursion
al=sp.Function('al')(th,ph)
H={k:sp.Function('H%d'%(k+4))(th,ph) for k in(-4,-2,0,2,4)}
tau_=lambda s,x: (Dp if s>0 else Dm)(x,0)/sp.sin(al)
sig_=lambda s: (Dp if s>0 else Dm)(al,0)*sp.cos(al)/sp.sin(al)
def rp(k): return ((m+k-2)/2*tau_(-1,al)*H[k-2]-(m+k)/2*sig_(1)*H[k])      # D_+H_{m+k}
def rm(k): return ((m+k)/2*sig_(-1)*H[k]-(m+k+2)/2*tau_(1,al)*H[k+2])      # D_-H_{m+k}
sol={}
for k in(-2,0,2):
    p,q=rp(k),rm(k); mm=m+k
    sol[sp.diff(H[k],th)]=(p+q)/2
    sol[sp.diff(H[k],ph)]=sp.sin(th)/(2*I)*(p-q-2*mm*sp.cot(th)*H[k])
lhs=(Dm(rp(0),m-1)-Dp(rm(0),m+1)+2*m*H[0]).subs(sol)
tp,tm,sg_p,sg_m=tau_(1,al),tau_(-1,al),sig_(1),sig_(-1)
Ep=Dp(tp,-1)-sg_p*tp; Em=Dm(tm,1)-sg_m*tm; B=tp*tm-Dp(sg_m,1)+2
rhs=(m-2)/2*Em*H[-2]+m*B*H[0]+(m+2)/2*Ep*H[2]
assert sp.simplify(sp.expand(lhs-rhs))==0
print("3. recursion E_- K_{m-2}+2B K_m+E_+ K_{m+2}=0: ok")
# 4. E and B in terms of y=cot(alpha).  Derivatives of al are replaced by independent symbols, cos^2 by 1-sin^2.
y=sp.cos(al)/sp.sin(al); s=sp.sin(al)
lap=Dm(Dp(y,0),-1)
S,C=sp.symbols('S C')
def flat(e):
    e=e.doit(); r={}
    for i,(a_,b_) in enumerate([(2,0),(1,1),(0,2),(1,0),(0,1)]):
        d=al
        for _ in range(a_): d=sp.diff(d,th)
        for _ in range(b_): d=sp.diff(d,ph)
        r[d]=sp.Symbol('d%d%d'%(a_,b_))
    for k in sorted(r,key=lambda k:-k.derivative_count): e=e.subs(k,r[k])
    e=e.subs({sp.sin(al):S,sp.cos(al):C,sp.cot(th):sp.Symbol('ct')/sp.Symbol('st'),sp.cos(th):sp.Symbol('ct'),sp.sin(th):sp.Symbol('st')})
    n=sp.numer(sp.together(e))
    n=sp.rem(sp.expand(n),C**2+S**2-1,C); n=sp.rem(sp.expand(n),sp.Symbol('ct')**2+sp.Symbol('st')**2-1,sp.Symbol('ct'))
    return sp.expand(n)
assert flat(Ep+s*Dp(Dp(y,0),-1))==0
assert flat(B-(2*s**4*Dp(y,0)*Dm(y,0)+s**2*y*lap+2))==0
assert flat(B-(2*s**4*Dp(y,0)*Dm(y,0)+s**2*y*lap+1))!=0
print("4. E_+=-sin(a) D_+D_+ cot a ; B=2 s^4 y_+y_- + s^2 y Lap y + 2: ok")
# 5. polynomial identity
Y,b,A=sp.symbols('Y b A')
print("5.",sp.factor(sp.expand(A-(Y-b)**2-Y*(1+Y**2)*(Y-b)+(1+Y**2)**2)), "(must vanish on the range of y)")
