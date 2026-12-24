#!/usr/bin/env python3
"""Exact alternative certificate for the normalized Schaffer second-variation
polynomial. Requires Python 3 and SymPy. This verifies 61 unisolvent actual
Laurent values, 39 held-out values, and three tensor-Bernstein cells.
It is an arithmetic certificate, not a Lean theorem and not a proof of
the analytic girth expansion. See the accompanying mathematical note.
"""
import json, math
from fractions import Fraction as F
import sympy as sp

DATA = json.loads(r'''[
  [
    0,
    0,
    "159780840622521497138237",
    "317483982520320000000"
  ],
  [
    0,
    1,
    "-105031297056548329383989",
    "26456998543360000000"
  ],
  [
    0,
    2,
    "33770883500223996611783",
    "1889785610240000000"
  ],
  [
    0,
    3,
    "-17052577367323431031257",
    "343597383680000000"
  ],
  [
    0,
    4,
    "13167372295567180222243013",
    "158741991260160000000"
  ],
  [
    0,
    5,
    "-2206276952448887380000087",
    "26456998543360000000"
  ],
  [
    0,
    6,
    "47152060278329513242403",
    "944892805120000000"
  ],
  [
    0,
    7,
    "-5747893101184355337099",
    "343597383680000000"
  ],
  [
    0,
    8,
    "686007416701535173947",
    "274877906944000000"
  ],
  [
    1,
    0,
    "-13970579040114000729281",
    "1202590842880000000"
  ],
  [
    1,
    1,
    "270908715741873637634453",
    "3779571220480000000"
  ],
  [
    1,
    2,
    "-1720155201296184666915567",
    "6614249635840000000"
  ],
  [
    1,
    3,
    "3102665807987979809558141",
    "5291399708672000000"
  ],
  [
    1,
    4,
    "-10058622232205969128529331",
    "13228499271680000000"
  ],
  [
    1,
    5,
    "2060141570899008775806211",
    "3779571220480000000"
  ],
  [
    1,
    6,
    "-95631675155539580035883",
    "472446402560000000"
  ],
  [
    1,
    7,
    "2155202813618953324551",
    "68719476736000000"
  ],
  [
    2,
    0,
    "64626109570009976395937",
    "529139970867200000"
  ],
  [
    2,
    1,
    "-12289115767386169574073",
    "21165598834688000"
  ],
  [
    2,
    2,
    "10960793260980543260089503",
    "6614249635840000000"
  ],
  [
    2,
    3,
    "-19363992577442410273941337",
    "6614249635840000000"
  ],
  [
    2,
    4,
    "36335193026984062248732389",
    "13228499271680000000"
  ],
  [
    2,
    5,
    "-2283167114554523523323491",
    "1889785610240000000"
  ],
  [
    2,
    6,
    "17938525793638857629391",
    "94489280512000000"
  ],
  [
    3,
    0,
    "-81609285013157312111562801",
    "105827994173440000000"
  ],
  [
    3,
    1,
    "147429517246963114667411291",
    "52913997086720000000"
  ],
  [
    3,
    2,
    "-646672825145696864213048871",
    "105827994173440000000"
  ],
  [
    3,
    3,
    "42962262273574692581594273",
    "5291399708672000000"
  ],
  [
    3,
    4,
    "-45001853481593923940368751",
    "9070970929152000000"
  ],
  [
    3,
    5,
    "7001552254197908562181533",
    "7559142440960000000"
  ],
  [
    3,
    6,
    "14054678940711324016647",
    "274877906944000000"
  ],
  [
    4,
    0,
    "1376197502190386193723114727",
    "423311976693760000000"
  ],
  [
    4,
    1,
    "-743955666543050551185281859",
    "84662395338752000000"
  ],
  [
    4,
    2,
    "3055345739372227101787305731",
    "211655988346880000000"
  ],
  [
    4,
    3,
    "-414783480621310365449073641",
    "30236569763840000000"
  ],
  [
    4,
    4,
    "56240630296537779164125697",
    "12094627905536000000"
  ],
  [
    4,
    5,
    "-4496889323001323451879",
    "219902325555200000"
  ],
  [
    5,
    0,
    "-4075279281189625916897617767",
    "423311976693760000000"
  ],
  [
    5,
    1,
    "26180151262275913697879783",
    "1374389534720000000"
  ],
  [
    5,
    2,
    "-959005222714663822914307457",
    "42331197669376000000"
  ],
  [
    5,
    3,
    "216288163177501664096082509",
    "15118284881920000000"
  ],
  [
    5,
    4,
    "-25032095501012475237695853",
    "12094627905536000000"
  ],
  [
    6,
    0,
    "8681729592968126853777508557",
    "423311976693760000000"
  ],
  [
    6,
    1,
    "-6081688041965426374567469191",
    "211655988346880000000"
  ],
  [
    6,
    2,
    "354546955064485622411755643",
    "15118284881920000000"
  ],
  [
    6,
    3,
    "-23398470460035480738876701",
    "2748779069440000000"
  ],
  [
    6,
    4,
    "202858972896065284717503",
    "1099511627776000000"
  ],
  [
    7,
    0,
    "-53574253707018016985676431",
    "1693247906775040000"
  ],
  [
    7,
    1,
    "224826353299558614576705463",
    "7559142440960000000"
  ],
  [
    7,
    2,
    "-41828262707575283717803227",
    "2748779069440000000"
  ],
  [
    7,
    3,
    "608078348738553899014263",
    "274877906944000000"
  ],
  [
    8,
    0,
    "84804801133643802143641723",
    "2418925581107200000"
  ],
  [
    8,
    1,
    "-1220182009865822313441136229",
    "60473139527680000000"
  ],
  [
    8,
    2,
    "33121259859811047997456969",
    "6047313952768000000"
  ],
  [
    9,
    0,
    "-4934842546999678482070803293",
    "181419418583040000000"
  ],
  [
    9,
    1,
    "61103068415812350327119499",
    "7559142440960000000"
  ],
  [
    9,
    2,
    "-435815062718726835023061",
    "549755813888000000"
  ],
  [
    10,
    0,
    "169646135371838002143819041",
    "12094627905536000000"
  ],
  [
    10,
    1,
    "-199200852724872047511501",
    "137438953472000000"
  ],
  [
    11,
    0,
    "-26105964988259001990555541",
    "6047313952768000000"
  ],
  [
    12,
    0,
    "659616370175977439447443",
    "1099511627776000000"
  ]
]''')
POINTS = json.loads(r'''[[45,9],[64,0],[64,12],[32,23],[60,56],[30,19],[22,22],[71,0],[50,48],[53,50],[34,7],[51,18],[61,53],[54,51],[72,37],[29,25],[64,3],[43,23],[55,25],[54,2],[54,28],[36,12],[63,42],[40,1],[58,33],[39,14],[30,24],[33,23],[63,15],[70,19],[20,9],[44,38],[13,6],[51,48],[42,15],[71,61],[57,42],[50,25],[71,30],[35,26],[70,35],[35,9],[51,27],[67,32],[38,1],[72,3],[21,11],[46,11],[33,21],[72,45],[39,13],[71,49],[28,7],[60,38],[60,40],[40,29],[63,40],[65,60],[12,1],[42,1],[26,2],[44,3],[24,5],[55,0],[47,37],[29,19],[56,35],[33,24],[70,36],[30,11],[48,37],[46,25],[47,40],[58,45],[53,28],[42,31],[46,12],[54,36],[47,13],[61,28],[71,48],[37,25],[60,25],[68,16],[65,3],[37,18],[62,46],[50,21],[62,29],[31,17],[61,13],[62,3],[41,33],[68,23],[72,13],[70,58],[52,18],[28,14],[29,2],[32,16]]''')
COEFF = [(0,1,-6249),(0,2,631),(0,3,9594),(0,4,-6558),
 (1,0,-33318),(1,1,73021),(1,2,-20151),(1,3,-25018),
 (2,0,169303),(2,1,-268088),(2,2,69638),(3,0,-418243),
 (3,1,398904),(3,2,-67179),(4,0,551241),(4,1,-215909),
 (5,0,-372659),(6,0,101677)]
W = 4*12*20*28*36*44
N = 72

def actual_laurent(i,j):
    d=N*N+i*i; e=d+j*j; D=4*e*e*d; DR=2*D*D; DT=D**3
    M=1000*DR**6*DT**4
    def const(x):return 0,[(x,0)]
    def scale(p,k):return p[0],[(a*k,b*k) for a,b in p[1]]
    def add(p,q):
        n=max(p[0],q[0]); r=[(0,0)]*(2*n+1)
        for t in (p,q):
            for a,x in enumerate(t[1]):
                b=a+n-t[0];r[b]=(r[b][0]+x[0],r[b][1]+x[1])
        return n,r
    def mul(p,q):
        n=p[0]+q[0]; r=[(0,0)]*(2*n+1)
        for a,(x,y) in enumerate(p[1]):
            if x==0 and y==0:continue
            for b,(z,t) in enumerate(q[1]):
                if z==0 and t==0:continue
                h,k=r[a+b];r[a+b]=(h+x*z-e*y*t,k+x*t+y*z)
        return n,r
    def powers(p,n):
        s=[const(1)]
        for _ in range(n):s.append(mul(s[-1],p))
        return s
    def get(p,k):
        j=p[0]+k
        return p[1][j] if j<len(p[1]) else (0,0)
    a=[i,-N,0];b=[j*N,j*i,-d];c=[N,i,j]
    X=[(1,[(v*e,b[k]),(0,0),(v*e,-b[k])])for k,v in enumerate(a)]
    sq=[mul(x,x) for x in X];dsq=[scale(x,4*c[k]) for k,x in enumerate(X)]
    R=const(-D*D);Rp=const(0)
    for k in range(3):
        R=add(R,scale(mul(sq[k],sq[k]),3))
        Rp=add(Rp,scale(mul(sq[k],dsq[k]),6))
    T=scale(mul(mul(sq[0],sq[1]),sq[2]),27);Tp=const(0)
    for k in range(3):Tp=add(Tp,scale(mul(mul(dsq[k],sq[(k+1)%3]),sq[(k+2)%3]),27))
    rr=powers(R,6);tt=powers(T,4);f=a0=const(0)
    for s,t,c0 in COEFF:
        fac=c0*DR**(6-s)*DT**(4-t)
        f=add(f,scale(mul(rr[s],tt[t]),fac))
        if s:a0=add(a0,scale(mul(mul(rr[s-1],Rp),tt[t]),fac*s))
        if t:a0=add(a0,scale(mul(mul(rr[s],tt[t-1]),Tp),fac*t))
    q=0
    for m in range(3,25):
        x,y=get(a0 if m%2 else f,m)
        if m%4==0: w=3*m*m*W//2
        elif m%4==2: w=(4-m*m)*W//2
        elif m%4==1:
            assert W%(2*(m+1))==0
            w=-(m-1)*(W//(2*(m+1)))
        else:
            assert W%(2*(m-1))==0
            w=-(m+1)*(W//(2*(m-1)))
        q+=4*(x*x+e*y*y)*w*(d*e if m%2 else 1)
    return F(q,W*M*M)

def invariants(i,j):
    a,b,c=N*N,i*i,j*j;e=a+b+c
    return F(3*(a*a+b*b+c*c)-e*e,2*e*e),F(27*a*b*c,e**3)

mon=[(i,j)for i in range(13)for j in range(9)if 2*i+3*j<=24]
assert [(i,j)for i,j,_,_ in DATA]==mon and len(mon)==61
C=[F(int(a),int(b)) for _,_,a,b in DATA]
assert len(POINTS)==100 and len({tuple(p)for p in POINTS})==100
for i,j in POINTS:
    r,t=invariants(i,j)
    candidate=sum(c*r**a*t**b for (a,b),c in zip(mon,C))
    assert candidate==actual_laurent(i,j),(i,j)
print("All 61 interpolation and 39 held-out exact Laurent values match")
# Nonzero determinant modulo prime implies nonsingularity over QQ.
p=1000000007
def mod(x):return (x.numerator*pow(x.denominator,-1,p))%p
A=[[pow(mod(r),i,p)*pow(mod(t),j,p)%p for i,j in mon]for r,t in (invariants(*point) for point in POINTS[:61])]
det=1
for i in range(61):
    j=next(j for j in range(i,61) if A[j][i])
    if i!=j:A[i],A[j]=A[j],A[i];det=-det
    a=A[i][i];det=det*a%p;inv=pow(a,-1,p)
    for j in range(i+1,61):
        m=A[j][i]*inv%p
        A[j]=[(x-m*y)%p for x,y in zip(A[j],A[i])]
assert det==378478294
print("Unisolvent 61×61 matrix: determinant modulo 1000000007 =",det)

u,v=sp.symbols('u v')
# Ordered square coordinates are the image of the unit parameter square:
# barycentric wedge weights (1-u)(1-v), u, (1-u)v at (1,0,0),(1/2,1/2,0),(1/3,...)
x=1-u/2-sp.Rational(2,3)*(1-u)*v
y=u/2+sp.Rational(1,3)*(1-u)*v
z=sp.Rational(1,3)*(1-u)*v
R=sp.Poly((3*(x*x+y*y+z*z)-1)/2,u,v,domain=sp.QQ)
T=sp.Poly(27*x*y*z,u,v,domain=sp.QQ)
P=sp.Poly(0,u,v,domain=sp.QQ)
Rs=[sp.Poly(1,u,v,domain=sp.QQ)]
Ts=Rs.copy()
for i in range(12):Rs.append(Rs[-1]*R)
for j in range(8):Ts.append(Ts[-1]*T)
for i,j,a,b in DATA:P+=Rs[i]*Ts[j]*sp.Rational(a,b)
P-=sp.Rational(1,16)
d,e=P.degree(u),P.degree(v)
print('polynomial degrees',d,e,'terms',len(P.terms()),flush=True)
A=[[F(0) for j in range(e+1)] for i in range(d+1)]
for (i,j),a in P.terms():A[i][j]=F(int(a.p),int(a.q))
# convert power coefficients to tensor Bernstein coefficients
B=[[F(0) for j in range(e+1)] for i in range(d+1)]
U=[[F(math.comb(i,k),math.comb(d,k)) if k<=i else F(0) for k in range(d+1)] for i in range(d+1)]
V=[[F(math.comb(j,k),math.comb(e,k)) if k<=j else F(0) for k in range(e+1)] for j in range(e+1)]
for i in range(d+1):
 for j in range(e+1):B[i][j]=sum(U[i][k]*A[k][j] for k in range(i+1))
B=[[sum(V[j][k]*B[i][k] for k in range(j+1)) for j in range(e+1)] for i in range(d+1)]
def split_row(w):
 n=len(w)-1;l=[w[0]];r=[w[-1]]
 for k in range(n):
  w=[(w[i]+w[i+1])/2 for i in range(len(w)-1)]
  l.append(w[0]);r.append(w[-1])
 return l,r[::-1]
def split_v(b):
 x,y=zip(*(split_row(w) for w in b))
 return [list(z) for z in x],[list(z) for z in y]
def tr(b):return [list(z) for z in zip(*b)]
def split_u(b):
 x,y=split_v(tr(b));return tr(x),tr(y)

# Only three cells are needed: split u at 1/2, then left half in v at 1/2.
ll,rr=split_u(B)
l0,l1=split_v(ll)
expected=[F(3812596152723005838179197,35984904514783150080000000),
 F(6928373060414301055797014725256583181823,36741810468933914019009303454679040000000),
 F(215375891226138942957601841815087295123,1327767289673501127733820113551360000000)]
mins=[min(min(row)for row in b)for b in (l0,l1,rr)]
assert mins==expected and min(mins)>0
assert min(mins)>F(5,48)
print("Three exact dyadic Bernstein cells:",mins)
print("Conditional on the polynomial identity justified in the note, q* > 1/6 everywhere.")
