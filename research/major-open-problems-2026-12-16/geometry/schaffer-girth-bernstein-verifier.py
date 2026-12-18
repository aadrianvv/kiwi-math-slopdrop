from fractions import Fraction as R
from functools import lru_cache
from math import comb

# f = sum c*A^i*B^j, with A=x^2y^2+y^2z^2+z^2x^2, B=x^2y^2z^2.
mon = [(1,0,15),(0,1,1569),(2,0,99),(1,1,-9662),(3,0,103),(0,2,40306)]
l = 2*max(2*i+3*j for i,j,c in mon)
d = l+3
assert l == 12

@lru_cache(None)
def trig(L,s,k):
    # Coefficient without (-i)^s of 2^L cos(t)^(L-s) sin(t)^s.
    if (L+k)%2:
        return 0
    n=(L+k)//2
    return sum(comb(L-s,n-j)*comb(s,j)*(-1)**(s-j)
               for j in range(s+1) if 0<=n-j<=L-s)

def evaluate(a,b,c):
    D=a+b+c
    S=a+b
    p=D*S
    r2=a*b*c*D
    # Homogeneous trig polynomials: index = sin power, entries in Z[r], r^2=r2.
    one=[(1,0)]
    C2pS2=[(1,0),(0,0),(1,0)]
    X=[(b*D,0),(0,2),(a*c,0)]
    Y=[(a*D,0),(0,-2),(b*c,0)]
    Z=[(0,0),(0,0),(S*S,0)]
    def mul(U,V):
        W=[[0,0] for _ in range(len(U)+len(V)-1)]
        for i,(x,y) in enumerate(U):
            for j,(v,w) in enumerate(V):
                W[i+j][0]+=x*v+r2*y*w
                W[i+j][1]+=x*w+y*v
        return [tuple(w) for w in W]
    def add(U,V,s=1):
        assert len(U)==len(V)
        return [(x+s*v,y+s*w) for (x,y),(v,w) in zip(U,V)]
    def powers(U,n):
        out=[one]
        for _ in range(n): out.append(mul(out[-1],U))
        return out
    A=add(add(mul(X,Y),mul(Y,Z)),mul(Z,X))
    B=mul(mul(X,Y),Z)
    ap=powers(A,max(i for i,j,c in mon))
    bp=powers(B,max(j for i,j,c in mon))
    norm=powers(C2pS2,l//2)
    pF=[(0,0)]*(l+1)
    dF=[[(0,0)]*(l-1) for _ in range(3)]
    for i,j,k in mon:
        padding=l//2-2*i-3*j
        coeff=k*p**padding
        pF=add(pF,mul(mul(ap[i],bp[j]),norm[padding]),coeff)
        for u,(V,W) in enumerate(((Y,Z),(X,Z),(X,Y))):
            if i:
                U=mul(mul(ap[i-1],bp[j]),mul(add(V,W),norm[padding]))
                dF[u]=add(dF[u],U,i*coeff)
            if j:
                U=mul(mul(ap[i],bp[j-1]),mul(mul(V,W),norm[padding]))
                dF[u]=add(dF[u],U,j*coeff)
    # r1^2=ab, r2'=cD, r=r1*r2. Store numerator in basis r1,r2.
    pG=[[0,0] for _ in range(l)]
    for U,j0,j1 in zip(dF,(-D,D,0),(-a,-b,S)):
        for i,(x,y) in enumerate(U):
            pG[i][0]+=j0*x; pG[i][1]+=j0*y*a*b
            pG[i+1][1]+=j1*x; pG[i+1][0]+=j1*y*c*D
    total=R(0)
    for k in range(4,l+1,2):
        Freal=Fimag=0
        for s,(x,y) in enumerate(pF):
            v=trig(l,s,k)
            if s%2==0:
                assert y==0
                Freal+=(-1)**(s//2)*v*x
            else:
                assert x==0
                Fimag+=(-1)**((s+1)//2)*v*y
        weight=k*k+2*(k*k-1)*(-1)**(k//2)+2
        total+=R(weight*(Freal*Freal+r2*Fimag*Fimag),2**(2*l)*p**l)
    for k in range(3,l,2):
        Greal=Gimag=0
        for s,(x,y) in enumerate(pG):
            v=trig(l-1,s,k)
            if s%2==0:
                assert y==0
                Greal+=(-1)**(s//2)*v*x
            else:
                assert x==0
                Gimag+=(-1)**((s+1)//2)*v*y
        weight=R(k-1,k+1) if k%4==1 else R(k+1,k-1)
        total-=weight*R(4*(a*b*Greal*Greal+c*D*Gimag*Gimag),2**(2*l-2)*D*D*p**(l-1))
    return total

# By symmetry it suffices to certify a>=b>=c where now a,b,c are normalized.
# Substitute a=1-u+u(1/2-v/6), b=u(1/2-v/6), c=uv/3 on the whole square.
def poly_add(A,B,c=1):
    for w,x in B.items():
        A[w]=A.get(w,0)+c*x
    return A

def poly_mul(A,B):
    C={}
    for (i,j),x in A.items():
        for (r,s),y in B.items():
            w=(i+r,j+s)
            C[w]=C.get(w,0)+x*y
    return C

def binom_poly(X):
    rows=[{(0,0):R(1)}]
    for i in range(l):
        c=dict(X); c[0,0]=c.get((0,0),0)-i
        rows.append({w:x/(i+1) for w,x in poly_mul(c,rows[-1]).items()})
    return rows

def build_power():
    nodes={(i,j):evaluate(i+1,j+1,d-i-j-2)
           for i in range(l+1) for j in range(l+1-i)}
    A=binom_poly({(0,0):R(d-1),(1,0):R(-d,2),(1,1):R(-d,6)})
    B=binom_poly({(0,0):R(-1),(1,0):R(d,2),(1,1):R(-d,6)})
    P={}
    for i,j in nodes:
        z=sum((-1)**(i+j-s-t)*comb(i,s)*comb(j,t)*nodes[s,t]
              for s in range(i+1) for t in range(j+1))
        poly_add(P,poly_mul(A[i],B[j]),z)
    return P

def to_bernstein(P):
    T=[[R(comb(i,j),comb(l,j)) if j<=i else R(0)
        for j in range(l+1)] for i in range(l+1)]
    return [[sum(T[i][r]*T[j][s]*v for (r,s),v in P.items() if r<=i and s<=j)
             for j in range(l+1)] for i in range(l+1)]

def split_line(row):
    left=[row[0]]; right=[row[-1]]
    while len(row)>1:
        row=[(x+y)/2 for x,y in zip(row,row[1:])]
        left.append(row[0]); right.append(row[-1])
    return left,right[::-1]

def split(M,j):
    if j==0: M=list(zip(*M))
    left,right=zip(*(split_line(list(row)) for row in M))
    if j==0: return list(zip(*left)),list(zip(*right))
    return left,right

if __name__=="__main__":
    P=build_power()
    for a,b,c in ((9,4,2),(10,7,1),(20,7,6),(1,1,1),(4,2,2),(1,0,0),(1,1,0)):
        if a+b+c==0 or a+b==0: continue
        u=R(2*b+c,a+b+c); v=R(3*c,2*b+c) if 2*b+c else R(0)
        value=sum(w*u**i*v**j for (i,j),w in P.items())
        assert value==evaluate(a,b,c)
    pending=[(to_bernstein(P),0)]
    n=0; depth=0; lower=None
    while pending:
        M,k=pending.pop()
        v=min(min(row) for row in M)
        if v>0:
            n+=1; depth=max(depth,k); lower=v if lower is None else min(v,lower)
        else:
            assert k<22
            pending.extend((Q,k+1) for Q in split(M,k%2))
    assert (n,depth,lower)==(8,5,R(11545971443192825,9919106711027712))
    assert lower>1
    print('8 dyadic leaves; depth 5; lower =',lower)
