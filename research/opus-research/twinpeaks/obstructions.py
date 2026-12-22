"""Exact integer checks of the counterexamples quoted in STATUS.md (section 5)."""
def orders(nb,S,start=0):
    """# of ways to complete the top-down order from the already placed set `start`;
    a vertex may be placed if it is in S or has a placed neighbour."""
    N=len(nb); full=(1<<N)-1; F=[0]*(1<<N); F[full]=1
    for s in range(full-1,-1,-1):
        if s&start!=start: continue
        F[s]=sum(F[s|1<<v] for v in range(N) if not s>>v&1 and (S>>v&1 or nb[v]&s))
    return F[start]
def mk(N,E):
    nb=[0]*N
    for a,b in E: nb[a]|=1<<b; nb[b]|=1<<a
    return nb
def f(nb,x,y): return orders(nb,1<<x|1<<y)-orders(nb,1<<x)-orders(nb,1<<y)
# 1. site reflection with one fixed vertex c=10: left v, right v+5
half=[(3,0),(3,1),(4,0)]
E=half+[(a+5,b+5) for a,b in half]+[(10,v) for v in(0,1,2,5,6,7)]
nb=mk(11,E); print("site reflection: f(x,y), f(x,theta y) =",f(nb,1,4),f(nb,1,9))
# 2. 4x4 torus, two-point symmetrisation of a placed set lowers/raises the number of completions
n=4; idx=lambda i,j:(i%n)*n+j%n
nb=mk(16,[(idx(i,j),idx(i+1,j)) for i in range(n) for j in range(n)]+[(idx(i,j),idx(i,j+1)) for i in range(n) for j in range(n)])
# left half columns 1,0 ; mirror j -> 3-j ; half-vertex h=2*i+j (j=0,1)
def st(L,R): 
    s=0
    for h in L: s|=1<<idx(h//2,h%2)
    for h in R: s|=1<<idx(h//2,3-h%2)
    return s
print("completions, polarised vs original set:",orders(nb,0,st({0,1,2,3},{1,2})),orders(nb,0,st({1,2,3},{0,1,2})))
# 3. Fourier coefficients of f on the 4x4 torus, divided by g (integers a/g shown as floats)
g=orders(nb,1); F=[[0 if (i,j)==(0,0) else f(nb,0,idx(i,j)) for j in range(n)] for i in range(n)]
import cmath
for k in((0,0),(1,0),(1,1),(2,0),(2,1),(2,2)):
    print("fhat",k,round(sum(F[i][j]*(1j**(k[0]*i+k[1]*j)).real for i in range(n) for j in range(n))/g,5))
