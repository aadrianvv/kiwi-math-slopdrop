"""Finite consistency tests. The proof does not depend on numerics."""
import mpmath as m
m.mp.dps=280

def convergents(digits):
    a0,a1,b0,b1=0,1,1,0
    for d in digits:
        a0,a1=a1,a0+d*a1
        b0,b1=b1,b0+d*b1
        yield a1,b1

# Our convergent routine expects the leading 0 for an angle in (0,1).
digits=[0]
centers=[]
for j in range(3,13):
    if (len(digits)+j-1)%2:
        digits.append(1)
    digits += [2]*j
    centers.append(len(digits)-1)
    digits += [1]*j
digits += [1]*60
seq=list(convergents(digits))
alpha=m.mpf(seq[-1][0])/seq[-1][1]
target_beta=m.sqrt(2)-1
target_A=(1+m.sqrt(5))/2
target_t=m.mpf(3)/7
seen=0
for j,i in zip(range(3,13),centers):
    p,q=seq[i]
    p0,q0=seq[i-1]
    assert abs(p*q0-q*p0)==1
    e,ep=q*alpha-p,q0*alpha-p0
    beta,A=m.mpf(q0)/q,-ep/e
    assert abs(beta-target_beta)<m.mpf(2)**(1-j)
    assert abs(A-target_A)<m.mpf(2)**(1-j)
    assert abs(abs(q*e)-1/(A+beta))<m.mpf("1e-180")
    n=int(m.nint((q/(2*target_t))**2))
    r=m.sqrt(n)
    for u,v in [(1,0),(0,1),(2,-3),(-1,4),(3,3)]:
        Q=u*q+v*q0
        delta=2*m.pi*(u*e+v*ep)
        linear=m.mpc(Q/(2*r),r*delta)
        exact=m.sqrt(n+Q)*m.exp(1j*delta)-r
        if n>10000:
            assert abs(linear-exact)<1000/r
        seen+=1
# Non-BA sample: a very large next partial quotient gives an arbitrarily short direction
for d in (10,100,10000,100000000):
    digits=[0,2,1,2,d]+[1]*18
    seq=list(convergents(digits))
    alpha=m.mpf(seq[-1][0])/seq[-1][1]
    p,q=seq[3]
    e=abs(alpha*q-p)
    r=m.sqrt(q/(4*m.pi*e))
    short=m.sqrt(2)*q/(2*r)
    assert short**2<2*m.pi/d
    assert m.pi/short>m.sqrt(m.pi*d/2)
print(f"{seen} centered linearization checks, 10 prescribed endpoint pairs, 4 cusp bounds passed")
