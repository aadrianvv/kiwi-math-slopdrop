"""Exact lower certificate at beta=5/7. Uses only Python integers."""
if not __debug__:
    raise RuntimeError("Enable assertions for this certificate")

N = 16
C = 10**7
STEPS = 128

def primitive(i):
    # floor(C N (7/12) (i/N)^(12/7))
    goal = (7*C)**7 * i**12
    low, high = 0, C*N + 1
    while low + 1 < high:
        m = (low + high)//2
        if (12*m)**7 * N**5 <= goal:
            low = m
        else:
            high = m
    assert (12*low)**7 * N**5 <= goal < (12*(low+1))**7 * N**5
    return low

u = [primitive(i+1) - primitive(i) - 1 for i in range(N)]
assert min(u) >= 0
x = [C]*N
for _ in range(STEPS):
    v = []
    for i, t in enumerate(u):
        s = u[N-1-i]
        for a in x:
            for b in x:
                left, right = t*a, s*b
                v.append(left+right)
                v.append(max(left,right))
    v.sort()
    size = 2*N*N
    x = [sum(v[j:j+size]) // (C*size) for j in range(0,len(v),size)]
    assert len(x) == N
print(sum(x), N*C)
assert sum(x) > N*C
