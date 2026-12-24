from fractions import Fraction as Q

p, s, r = Q(89,250), Q(1,2), Q(43,80)
d = r*r*(-r**3+r*r-s*r+s-p)
w = 1-d/(p*s)
assert (d,w) == (Q(8396309,3276800000),Q(574874091,583270400))
assert 0 < w < 1

a = [Q(1), -Q(1), s, p-s, Q(0), d]
b = [a[0]]
for x in a[1:]:
    b.append(x+r*b[-1])
assert b.pop() == 0
assert b == [Q(1), Q(-37,80), Q(1609,6400),
             Q(-4541,512000), Q(-195263,40960000)]
c = [x*2**i for i,x in enumerate(b)]  # 2^4 b(z/2)
while len(c) > 1:
    a0, e = c[0], c[-1]
    assert abs(e) < abs(a0)
    c = [a0*x-e*y for x,y in zip(c,c[::-1])][:-1]
assert c[0] != 0

L = 3276800000
def integer(x):
    assert x.denominator == 1
    return x.numerator

D2, D3, D5 = map(integer, (s*L**2, (p-s)*L**3, d*L**5))
N3 = integer((p*w-s)*L**3)
H = [1]
def h(n):
    return H[n] if n >= 0 else 0

for n in range(1,1000):
    H.append(L*h(n-1)-D2*h(n-2)-D3*h(n-3)-D5*h(n-5))
assert all(x > 0 for x in H)
G = [D2*h(n-2)+N3*h(n-3)+D5*h(n-5) for n in range(1000)]
assert all(x >= 0 for x in G)
assert [n for n,x in enumerate(G) if x == 0] == [0,1,5]
assert 20*10**8*208**1000 < 215**1000
