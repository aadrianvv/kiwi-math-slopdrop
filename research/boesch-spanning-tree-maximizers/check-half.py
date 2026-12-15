from itertools import product
from math import comb
from sys import argv
from sympy import QQ as Q
from sympy.polys.rings import ring

assert argv[1:] in ([], ['--endpoint'])
endpoint = argv[1:] == ['--endpoint']

R, x, y = ring("x,y",Q)
checks = 0
def positive(F, open_left=False):
    global checks
    m, n = F.degree(x), F.degree(y)
    coeff = [[Q(0) for j in range(n+1)] for i in range(m+1)]
    for (a,b), c in F.terms():
        for i in range(a,m+1):
            p = c*comb(m-a,i-a)
            for j in range(b,n+1):
                coeff[i][j] += p*comb(n-b,j-b)
    assert min(min(row) for row in coeff)>=0
    assert all(coeff[i][j]>0 for i in ((m,) if open_left else (0,m)) for j in (0,n))
    checks+=1

def tiny():
    a=x/5
    c=Q(5,4)
    P=(1+c)**2+1-a*a
    N=(1-c)**2+1-a*a
    J=(c+2-a)**2+(c-a)**2
    positive(2*P**2-(2*c+Q(25,18)*N)*(4*P-(1-a)*J))

def direct(r0,amax,beta):
    a=Q(1,5)+(amax-Q(1,5))*x
    r=r0+(1-r0)*y
    c=Q(3,2)
    m=(a,a,r-a,1-a)
    V=((c+2-a)/2,(-c-a)/2,R.zero,-a)
    Y=((c-2+a)/2,(a-c)/2,R.zero,a)
    f=(c-9*a/10,R(-Q(13,20)),-9*a/20,-2*a/5)
    mult=(1+r)*(1-beta)
    def K(i,j):
        return Y[i]*Y[j]-mult*f[i]*f[j]
    B=K(1,1)
    C=2*K(1,2)-B
    A=2*K(0,2)-C
    D=2*K(0,3)-A
    price=A,B,C,D
    base=-c*a*mult+sum(m[i]*(mult*(2*V[i]*f[i]-f[i]**2)-(1+r-beta)*Y[i]**2+r*price[i]) for i in range(4))
    gaps=[]
    for i in range(4):
        for j in range(i,4):
            p=K(i,j)-(price[i]+price[j])/2
            if p:
                gaps.append((1+(i!=j))*m[i]*m[j]*p)
    assert len(gaps)==6
    for mask in product((0,1),repeat=len(gaps)):
        positive(base+sum(t*v for t,v in zip(mask,gaps)))

rays=(
 (2,0,0,0,0),(2,0,2,0,0),(2,1,0,0,0),(2,1,1,0,0),
 (2,1,1,0,1),(2,1,2,0,1),(2,2,0,2,0),(2,2,2,2,2))

def coupled(lo,hi,rmin,s,h):
    d=lo+(hi-lo)*x
    r=rmin+(d-rmin)*y
    g=d-r
    a=1-d
    rho=1-r
    q=d+g
    z=Q(7,10)
    L=(1+rho)**2*rho
    A=rho*(2+(1-s)*q+2*g+g*q-s*q*q/2)+(a-s)*(1+rho)
    B=(1+rho)*rho*(3-s+(1-s)*q+g)
    C=(1+rho)*rho*(1-s+g-s*q)
    M=((A,-B/2,-C/2),(-B/2,L*(1-s/2),L*(1-s)/2),(-C/2,L*(1-s)/2,-L*s/2))
    denom=A*(M[1][1]+2*z*M[1][2]+z*z*M[2][2])-(M[0][1]+z*M[0][2])**2
    det=sum(M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]-M[1][(i+2)%3]*M[2][(i+1)%3])for i in range(3))
    positive(A)
    positive(denom)
    positive(-det)
    def bil(v,w):
        return sum(v[i]*M[i][j]*w[j] for i in range(3)for j in range(3))
    f=(h*d,0,0)
    t=(h*d,0,h*d)
    def score(I,E,U,V,W,J,K):
        base=(1+rho)*rho*d*(a*r+s*g+s*d*r/2)*I
        base+=A*E-B*U-C*V+L*((1-s/2)*W+(1-s)*J-s*K/2)
        base+=2*(bil(f,(U,W,J))+bil(t,(V,J,K)))
        base-=bil(f,f)*((g+g*g)*I-W)+bil(t,t)*((d+d*d)*I-K)-2*bil(f,t)*J
        err=2*z*z*d*U+(1+h*d)**2*d*(2*V+r*d*I)
        err+=2*h*d*(z*(d*U+J)-(1+h*d)*(d*(V+r*d*I)+K))
        err+=h*h*d*d*(d+3*d*d)*I-2*d*(1+h*d)*z*(2*U+V-E-W-J)
        return denom*base+Q(25,18)*det*err
    def pos(F):
        if lo==0:
            e=min(i for (i,j),c in F.terms())
            F=R.from_dict({(i-e,j):v for (i,j),v in F.terms()})
        positive(F,open_left=(lo==0))
    b=score(1,0,0,0,0,0,0)
    if endpoint and lo == 0:
        b -= Q(1,1000)*d*r
    k=score(0,0,0,0,0,0,1)
    pos(b)
    pos(b+r*d*k)
    for w in rays:
        u=score(0,*w,0)
        pos(u)
        if w[2]:
            pos(w[2]*(b+d*d*k)+d*g*u)

def phi_poly(k,z):
    return sum((-1)**(i+1)*z**i/i for i in range(3,k+1))
for lo,hi,znum in ((0,9,222),(9,12,286),(12,15,331),(15,18,363),(18,20,380)):
    a,b,z=Q(lo,60),Q(hi,60),Q(znum,1000)
    assert b*(1-b)-Q(7,25)**2<z*z
    assert phi_poly(7,z)+phi_poly(7,-Q(7,25))<phi_poly(8,a)

tiny()
direct(Q(2,3),Q(2,3),Q(7,25))
direct(Q(19,20),Q(37,50),Q(9,40))
coupled(Q(0),Q(1,10),Q(0),Q(3,10),Q(13,20))
coupled(Q(1,10),Q(13,50),Q(0),Q(3,10),Q(1,2))
coupled(Q(13,50),Q(1,3),Q(1,20),Q(1,5),Q(3,10))
assert checks==183
print("5 log intervals and 183 positive certificates verified")
