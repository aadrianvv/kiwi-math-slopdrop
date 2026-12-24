from fractions import Fraction as F
a, b = F(4,5), F(7,10)
s, t = (b,a), (1-b,F(0))
w = (1,1,0,1,0,1,0,1,0)

# Period probability x and gain g.
p, q = F(1), F(0)
for u in w:
    p, q = s[u]*p, s[u]*q+t[u]
x, reward = q/(1-p), F(0)
for u in w:
    reward += u*x
    x = s[u]*x+t[u]
g = reward/9
assert g == F(1854185,5398383)
A = []
for j in range(9):
    p, v = F(1), F(0)
    for k in range(9):
        u = w[(j+k)%9]
        v += p*u
        p *= s[u]
    A.append(v/(1-p))
B = [F(0)]
for j in range(8):
    B.append(B[-1]+g-t[w[j]]*A[j+1])
assert B[-1]+g-t[w[8]]*A[0] == 0

def canon(z):
    while len(z)>1 and int(z[-2]) == w[(int(z[-1])-1)%9]:
        z = z[:-2]+str((int(z[-1])-1)%9)
    return z

def line(z):
    j = int(z[-1])
    u, v = A[j], B[j]
    for c in z[-2::-1]:
        h = int(c)
        u, v = h+s[h]*u, v+t[h]*u-g
    return u, v

Z = '006 008 001 02 04 06 08 01 2 4 6 8 1 3 5 7 0 13 15 17 10 113 115'.split()
L = [line(z) for z in Z]
assert all(L[i][0]<L[i+1][0] for i in range(22))
X = [F(0)]+[(c-d)/(v-u) for (u,c),(v,d) in zip(L,L[1:])]+[F(1)]
assert all(x<y for x,y in zip(X,X[1:]))
P = [(h,canon(str(h)+z)) for z in Z for h in (0,1)]
assert sorted(z for h,z in P if z in Z)==sorted(Z)
f = lambda x: max(u*x+v for u,v in L)
gap = min(f(x)-u*x-v for h,z in P if z not in Z
          for u,v in [line(z)] for x in X)
assert gap == F(10555,10796766)
first = {z:h for h,z in P if z in Z}
assert [first[z] for z in Z] == [0]*12+[1]*11
assert X[12] == F(372461,703125)
