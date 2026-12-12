"""Integer interval check for four Abundo--Pirozzi comparisons."""
from math import prod
from fractions import Fraction as Q

L = 10**20
pi0 = 314159265358979323846
n, N = 200, 60

def ceil(a,b):
    return -(-a//b)

def scaled_bounds(x):
    return int(x*L), ceil(x.numerator*L,x.denominator)

def cosh_bounds(x):
    # x is nonnegative, scaled by L, and x/L <= 64
    assert 0<=x<=64*L
    a=b=r=s=L
    for j in range(1,121):
        d=L**2*(2*j-1)*(2*j)
        a=a*x*x//d
        b=ceil(b*x*x,d)
        r+=a
        s+=b
    return r,s+b   # remaining terms decrease by a factor at least two

def cos_bounds(alpha):
    x=2*alpha*Q(pi0,L)
    S=y=Q(1)
    for j in range(1,20):
        y*=-x*x/((2*j-1)*(2*j))
        S+=y
    assert abs(y)<Q(1,L)
    a,b=scaled_bounds(S)
    return a-2,b+2     # next term and the error in pi

def power_bounds(u,d):
    # u**(2*d)
    p,q=(2*d).as_integer_ratio()
    a,b=L,3*L
    goal=L**q*u.numerator**p
    while b-a>1:
        m=(a+b)//2
        if m**q*u.denominator**p<=goal:
            a=m
        else:
            b=m
    assert a**q*u.denominator**p<=goal<=b**q*u.denominator**p
    return a,b

def log_lower(x):
    # Return a lower bound for L log(x/L)
    assert x>0
    z=(x-L)*L//(x+L)
    assert abs(z)*4<=3*L
    s=0
    for j in reversed(range(80)):
        s=L//(2*j+1)+s*z*z//L**2
    # z may be negative. Horner accumulates <2/(1-(3/4)^2) scaled units.
    # The unscaled series tail is <=2*(3/4)^161/(161*(1-(3/4)^2)).
    return 2*z*s//L-16

def cost_upper(q):
    return -log_lower(q)-log_lower(13*L-12*q)//12

def run(h,u,target):
    d=1+h
    A,B=power_bounds(u,d)
    C,D=cos_bounds(h)
    def factors(i):
        # x=i/n.  z has units of 1/n.  H(z)=(1+x^2/z^2)/(1+(x/u)^2/z^2).
        def rat(z):
            return ((z*z+i*i)*u.numerator**2,z*z*u.numerator**2+i*i*u.denominator**2)
        def block(start,count):
            numer,denom=zip(*(rat(start+n*j) for j in range(count)))
            return prod(numer),prod(denom)
        k=int(n*d)
        assert k==n*d
        a,b=block(n//2,N+1)
        c,e=rat(n//2+n*(N+1))
        f,g=block(n//2+k,N)
        xl=2*pi0*i*u.denominator//(n*u.numerator)
        xr=ceil(2*(pi0+1)*i*u.denominator,n*u.numerator)
        m=cosh_bounds(xl)[0]
        M=cosh_bounds(xr)[1]
        # increasing factor H(.5) ... H(N+.5), possibly times H(N+1.5)
        # decreasing factor (cosh+1)/(cosh+cos) divided by denominator block
        return (a,b,a*c,b*e,(M+L)*g,(M+D)*f,(m+L)*g,(m+C)*f)
    prev=factors(0)
    total=0
    for i in range(1,10*n+1):
        curr=factors(i)
        lo=prev[0]*curr[4]*L**2//(prev[1]*curr[5]*B)
        hi=ceil(curr[2]*prev[6]*L**2,curr[3]*prev[7]*A)
        assert 0<lo<=hi<=106*L//100
        total+=max(cost_upper(lo),cost_upper(hi))
        prev=curr
    assert 1000*total < n*L*target
    print(h, u, 'integral on [0,10] below', Q(target,1000))

for h,u,target in [(125,1048,10),(150,1080,20),(200,1167,68),(250,1292,178)]:
    run(Q(h,1000),Q(u,1000),target)
