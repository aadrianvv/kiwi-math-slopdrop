"""Integer replay for Karlin, finite residual orders 7 <= n < 256.
Python 3, standard library; run without -O.
"""
from math import factorial, isqrt
from collections import Counter
assert __debug__
P = 10**34
count = Counter()

# Closed intervals with signed integer endpoints, in units 1/P.
class I:
    __slots__ = ('a','b')
    def __init__(self,a,b):
        assert a<=b
        self.a,self.b=a,b
    def __add__(x,y):
        y=box(y)
        return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):
        return I(-x.b,-x.a)
    def __sub__(x,y):
        return x+-box(y)
    def __rsub__(x,y):
        return y+-x
    def __mul__(x,y):
        if type(y) is int and y>=0:
            return I(x.a*y,x.b*y)
        y=box(y)
        v=x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b
        return I(min(v)//P,-(-max(v)//P))
    __rmul__=__mul__
    def __truediv__(x,y):
        if type(y) is int:
            assert y>0
            return I(x.a//y,-(-x.b//y))
        assert y.a>0
        v=x.a*P,x.b*P
        return I(v[0]//(y.b if x.a>=0 else y.a),
                 -(-v[1]//(y.a if x.b>=0 else y.b)))
    def __rtruediv__(x,y):
        return box(y)/x
    def __pow__(x,n):
        assert type(n) is int and n>=0
        if n==0:
            return box(1)
        y=x
        for a in bin(n)[3:]:
            y=y*y
            if a=='1':
                y=y*x
        return y
    def root(x):
        assert x.a>=0
        return I(isqrt(x.a*P),1+isqrt(x.b*P))
    def upper_power(x,k,n):
        assert x.a>=P and 0<k<n
        # exponent rounded up to denominator 2^20
        q=-(-(k<<20)//n)
        assert 0<q<2**20
        v=box(1)
        for _ in range(20):
            v=(x*v if q&1 else v).root()
            q//=2
        return v
def box(x):
    if type(x) is I: return x
    assert type(x) is int
    return I(x*P,x*P)
def frac(a,b):
    return box(a)/b
def small(*args):
    return min(args,key=lambda w:w.b)
def big(*args):
    return max(args,key=lambda w:w.b)
def decay(t):
    assert t.a>=0
    return (1/(1+t/2**24))**(2**24)
def nth(x,n):
    a,b=0,2*n*P
    v=x*P**n
    assert b**n>v
    while b>a+1:
        c=(b+a)//2
        if c**n<=v: a=c
        else: b=c
    return I(a,b)
def atan1(m):
    s=box(0)
    for h in range(24):
        s+=frac((-1)**h,(2*h+1)*m**(2*h+1))
    return s+I(0,frac(1,49*m**49).b)
pi=16*atan1(5)-4*atan1(239)
assert 31415926*P<pi.a*10**7<=pi.b*10**7<31415927*P
def sine(t):
    s=box(0)
    for i in range(15,-1,-1):
        s=frac((-1)**i,factorial(2*i+1))+t*t*s
    return t*s+I(0,((t**33)/factorial(33)).b)

# Endpoint spline witnesses. Verify all norm constraints independently.
triples = [(1036410,1275793,1356731),(979369,1175471,1240596),
           (933372,1098239,1152236),(895568,1037044,1082871),
           (863985,987409,1027029),(837217,946358,981133),
           (814245,911848,942750),(794310,882426,910175),
           (776847,857044,882181)]
def spline(n):
    a,b,c=triples[n-7]
    lo=hi=0
    for p,q in ((0,a),(a,b),(b,c)):
        for i in range(32):
            u=p*(32-i)+i*q
            w=u+q-p
            for j in range(n+1):
                v=sum(z*(32*y-u)**(n-j)*(32*y-w)**j
                      for z,y in [(2,a),(-2,b),(1,c)] if 32*y>=w)
                lo,hi=min(lo,v),max(hi,v)
    assert (hi-lo)*2**(n-1) < 2*(32*10**6)**n

# h^n T_n((g+X)/h)
def nodal(n,k,D):
    h=n*n
    g=h-{3:23,4:31,5:40}[k]
    u,v=[1],[g,1]
    for _ in range(2,n+1):
        w=[0]*(len(v)+1)
        for i,z in enumerate(v):
            w[i]+=2*g*z
            w[i+1]+=2*z
        for i,z in enumerate(u):
            w[i]-=h*h*z
        u,v=v,w
    assert min(v[k+1:])>0
    d=n*n-k*k
    w=factorial(k)*v[k]
    z=factorial(k+1)*v[k+1]
    assert 25*9**k*(w*w*d+(h*h-g*g)*z*z)<4**k*(D*h**(n-k))**2*d
    count['central nodal']+=1
    return frac(1,5)

def collar(n,k,r,A,s):
    b=frac(7,10)*A/(1+A/2)
    if n<=80 and r<=7:
        b=small(b,frac(39 if n<20 else 42 if n<50 else 46,100))
        if (n,r)==(16,4):
            b=frac(39,100)
        d=b*(frac(999,1000) if r==4 else frac(4,5))
        e=[1]+[0]*(r-1)
        for j in range(n-1):
            y=min(b.a,(2*s[j]**2).a)-(d/2).b
            for i in range(r-1,0,-1):
                e[i]+=y*e[i-1]
        assert min(e)>0
        m=box(2)
        for i in range(k):
            m=m*b*(n+i)/(2*i+1)
        assert m.b<(1-(1-d/b)**r).a
        count['collar polynomial']+=1
    else:
        assert k>=25
        d=A*A/4
        count['collar barrier']+=1
    assert (n*(2*b)**(n-1)).b<P and d.b<b.a
    return d

def upper(n,k,r,A,s,D):
    B=frac(n*n-k*k,2*k+1)
    def rel(i):
        return frac(n*n-(k+i)**2,2*k+2*i+1)/B
    H=k*(1-A*A)
    beta=rel(1)
    near=frac(n-1,(k+1)*(n-1+k))*(4+frac(2*(k+1),r-1)).upper_power(k,n)
    if n>=16 and (k>=25 or (r<=7 and n<=80)):
        d=collar(n,k,r,A,s)
        t=B*d
        q=(1+d)/(1-d)*decay(beta*t)/(r*beta)
        w=B*(1+d)*(1-d)**(r-1)/(r*(r-1))
        near=small(near,frac(2,2*k+1)*(1+beta*t)*decay(rel(2)*t)+small(q,w))
    cen=frac(3,2*k+1)
    if 12<=n<=80 and k<=5:
        cen=small(cen,nodal(n,k,D))
    if k>=25:
        z=1-(1-frac(k*(k+1),n*n)).root()
        t=B*z
        F=beta*(2*k+3)/(2*k+1)+((2*k+3)*beta/(t*(2-z))).root()/2
        E=((2-z)/(z*(n*n-(k+1)**2))).root()
        w=1-(beta*t-1)/(r-2)
        assert w.a>0
        E=E*w**(r-2)
        u=frac(1,r)
        cen=small(cen,E*(1+small(B,4*H)*(u+((1-u-beta)*F).root())))
    return big(cen,near)

def verify(n,k,r,s,D,T,b):
    Y=upper(n,k,r,frac(k,n),s,D)
    if 7<=n<=15:
        u,v,w=triples[n-7]
        Z=frac((2*u**r-2*v**r+w**r)*factorial(n)*2**(n-1),
               10**(6*r)*factorial(r)*D)
        if Z.a>Y.b:
            count['spline']+=1
            return
    assert n>=12
    raw=b*T**k/D
    R=s[k]/s[r+1]
    S=s[k+1]/s[r]
    Q=frac(144,100)*(1/(1+S/(2*R))-frac(1,3))
    if (raw*Q).a>Y.b:
        count['gamma']+=1
        return
    for z in (10,25,50,100,150,3):
        a=frac(z,100)
        F=(frac(278,100)/(2*n/pi-3*a/2).root()+frac(23,10*n))/pi
        G=small(1/a.root(),frac(n,n-1)/(pi*a*a.root()))
        delta=a*(S-R)/(1+a*S)
        J=raw*R.root()/((1+a*R)**3).root()*(1-4*delta.root()/pi)
        if J.a>0 and (J/Y).a**n > F.b**r*G.b**k:
            count['fractional']+=1
            return
    raise AssertionError((n,k))

for n in range(7,256):
    if n<=15: spline(n)
    s=[sine(pi*i/(2*n)) for i in range(n+1)]
    T=nth(factorial(n)*2**(n-1),n)
    D,b=1,box(1)
    for k in range(1,n-3):
        r=n-k
        D,q=divmod(D*(n*n-(k-1)**2),2*k-1)
        assert not q
        b=b*s[r+1]/s[k]
        if k<3 or min(k,r)>=50: continue
        verify(n,k,r,s,D,T,b)
        count['pairs']+=1
print(sorted(count.items()))
