# Python 3.10+, SymPy and NumPy. Do not disable assertions.
from math import comb, lcm
from sympy.polys.rings import ring
from sympy import QQ as q
import numpy as np

R, A, Y, Z, t = ring("A,Y,Z,t", q)
e = [R.one, R.one, R(q(1,4)), -A, A*(2*Y-q(1,2)), A*(Y-Z)]

# Newton sums, then trace g over the five roots.
p = [R(5)]
for i in range(1, 61):
    p.append(sum((-1)**(j+1)*e[j]*(R(i) if j==i else p[i-j])
                 for j in range(1,min(5,i)+1)))

def trace(g, shift=0):
    return sum(A**a * Y**b * Z**c * v * p[u+shift]
               for (a,b,c,u),v in g.terms())

def clean(g):
    # remove the maximal common power of A
    r = min(i for (i,j,k,u),v in g.terms())
    return R.from_dict({(i-r,j,k,u):v for (i,j,k,u),v in g.terms()})

# Elementary symmetric functions of the other four roots and
# of their images h-x_j, with t=x_i.
f = [R.one]
for i in range(1,5):
    f.append(e[i]-t*f[-1])

def shifted(h):
    return [sum((-1)**j*comb(4-j,i-j)*f[j]*h**(i-j)
                for j in range(i+1)) for i in range(5)]

P4 = sum((-1)**j*f[j]*(1-t)**(4-j) for j in range(5))
_,a,b,c,d = shifted(R(q(1,2)))
D = a*b*c - c*c - a*a*d
Dp = (4*b*c + 3*a*a*c + 2*a*b*b - 4*c*b - 8*a*d - a*a*c)/2
W = P4*D
Wtot = trace(W)/5

h = 1+t
_,a,b,c,d = shifted((1-t)/4)
Q4 = 256*d
P3 = -64*(a**3 - 3*a*b + 3*c)
z = 9*t*t*h*h
U = 1152*z + 53*Q4 - 61*P3*h
V = 1315*h**4 - 1691*z + 172*Q4 + 95*P3*h
P = B = R.one
for j in range(44):
    B = B*(1-8*t)*q(15+2*j,18*(j+1))
    P += B
assert 1 < sum(v for (i,j,k,u),v in P.terms() if u==0) < 3
H = trace(-t*P*(U*W + V*h*Dp*P4/12)) - Wtot/10
assert min(i for (i,j,k,u),v in H.terms()) == 1
target = clean(H)

def det(M):
    if len(M)==1:
        return M[0][0]
    return sum((-1)**i*z*det([r[:i]+r[i+1:] for r in M[1:]])
               for i,z in enumerate(M[0]))

# All tests except the last are nonpositive at a feasible point.
tests = [sum((-1)**i*e[i]*q(-1,4)**(5-i) for i in range(6))]
for weight, sizes in [(R.one, (3,4,5)), (1-2*t, (3,4))]:
    for size in sizes:
        tests.append(-clean(det([[trace(weight,i+j) for i in range(size)]
                                 for j in range(size)])))
tests.append(target)

# Integer lower bounds on ordinary Bernstein coefficients after
# multiplication by a positive common scalar for each polynomial.
def grid(g):
    deg = tuple(int(v) for v in g.degrees()[:3])
    M = np.zeros(tuple(x+1 for x in deg), dtype=object)
    L = lcm(*(int(v.denominator) for _,v in g.terms()))
    for (i,j,k,u),v in g.terms():
        assert u==0
        M[i,j,k] = int(v*L)
    for axis,(x,y,n) in enumerate(zip((0,-4,0),(2,6,1),deg)):
        C = lcm(*(comb(n,i) for i in range(n+1)))
        T = np.array([[sum(comb(i,j)*comb(a,j)*x**(i-j)*y**j
                            *(C//comb(n,j))*16**(n-i)
                            for j in range(min(i,a)+1))
                       for i in range(n+1)] for a in range(n+1)], dtype=object)
        M = np.moveaxis(np.tensordot(T,M,axes=(1,axis)),0,axis)
    m = int(np.max(np.abs(M)))
    M = M//(1 + m//(1<<59))
    assert np.max(np.abs(M)) <= 1<<59
    return M.astype(np.int64)

def halves(c,k):
    a = np.moveaxis(c,k,0)
    b,d = np.empty_like(a),np.empty_like(a)
    for i in range(len(a)):
        b[i],d[-1-i] = a[0],a[-1]
        if len(a)>1:
            a = (a[1:]+a[:-1]) >> 1
    return np.moveaxis(b,0,k),np.moveaxis(d,0,k)

def verify(L,depth=0):
    if any(c.min()>0 for c in L):
        return 1,depth
    assert depth<30
    children = list(zip(*(halves(x,depth%3) for x in L if x.max()>0)))
    assert len(children)==2
    n,a = verify(children[0],depth+1)
    r,b = verify(children[1],depth+1)
    return 1+n+r,max(a,b)

print(target.degrees(),len(target),verify([grid(g) for g in tests]))
