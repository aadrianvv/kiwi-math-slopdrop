data = [
    ([7], [91,71,5,58,113,14,68]),
    ([6,1], [14,52,78,95,7,123,90]),
    ([5,2], [53,104,62,123,33,47,1]),
    ([5,1,1], [92,57,8,15,63,104,120]),
    ([4,3], [53,91,21,33,10,26,102]),
    ([4,2,1], [61,100,71,98,120,79,72]),
    ([4,1,1,1], [60,50,101,64,30,40,46]),
    ([3,3,1], [72,23,28,63,54,59,83]),
    ([3,2,2], [75,88,54,80,69,51,90]),
    ([3,2,1,1], [71,62,79,84,47,74,122]),
    ([3,1,1,1,1], [28,76,75,94,108,70,85]),
    ([2,2,2,1], [45,7,62,49,116,22,58]),
    ([2,2,1,1,1], [44,40,81,59,47,112,57]),
]

I = [1 << j for j in range(7)]
def app(A, v):
    out = 0
    for j in range(7):
        if (v >> j) & 1:
            out ^= A[j]
    return out

def mul(A, B):
    return [app(A, v) for v in B]

def pow_mat(A, k):
    P = I
    for _ in range(k):
        P = mul(A, P)
    return P

def inverse_jordan(parts):
    N = [0]*7
    k = 0
    for r in parts:
        for j in range(1, r):
            N[k+j] = 1 << (k+j-1)
        k += r
    # (I+N)^(-1) = I+N+...+N^6 in characteristic two.
    R = I[:]
    for j in range(1, 7):
        R = [a^b for a,b in zip(R,pow_mat(N,j))]
    return R

def poly_mod(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a
for degree in (1,2,3):
    for b in range(1 << degree, 1 << (degree+1)):
        assert poly_mod(131, b) != 0

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n,cap),0,-1):
        for rest in partitions(n-a,a):
            yield (a,)+rest

def vanishes(A):
    return pow_mat(A,7) == [a^b for a,b in zip(A,I)]
seen = set()
for parts,A in data:
    p = tuple(parts)
    assert p not in seen
    seen.add(p)
    B = mul(inverse_jordan(parts),A)
    assert vanishes(A) and vanishes(B), parts
assert seen == set(partitions(7,7))-{(1,)*7,(2,)+(1,)*5}
print("PASS: irreducible degree seven; 13 witnesses; 15 partitions")
