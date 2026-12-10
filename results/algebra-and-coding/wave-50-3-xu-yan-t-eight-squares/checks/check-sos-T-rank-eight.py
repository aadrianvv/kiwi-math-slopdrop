"""Exact verifier for a real rank-at-most-eight Gram matrix of Xu–Yan's T."""
import json
from itertools import combinations_with_replacement
from pathlib import Path
from fractions import Fraction

data=json.loads(Path(__file__).with_name("rank-eight-certificate.json").read_text())
D=data['D']; X=data['x']; M=data['inv']; pivots=data['p']
assert isinstance(D,int) and D>0
assert len(pivots)==8 and len(set(pivots))==8 and all(0<=i<16 for i in pivots)
fixed={(pivots[i],j) for i in range(8) for j in range(i+1,8)}
free=[(i,j) for i in range(16) for j in range(8) if (i,j) not in fixed]
idx={v:i for i,v in enumerate(free)}
assert len(free)==len(X)==len(M)==100 and all(len(row)==100 for row in M)
assert all(isinstance(z,int) for row in (X,*M) for z in row)
rp=list(combinations_with_replacement(range(4),2)); keys=[(r,c) for r in rp for c in rp]
coeff={key:[] for key in keys}
# Independently expand the eight square polynomials coefficient by coefficient.
for component in range(8):
    terms=[(divmod(cell,4), idx[cell,component]) for cell in range(16) if (cell,component) in idx]
    for (a,A) in terms:
        for (b,B) in terms:
            (i,j),(k,l)=a,b
            coeff[tuple(sorted((i,k))),tuple(sorted((j,l)))].append((A,B))
f=[]; J=[]; C=0
for r,c in keys:
    pairs=coeff[r,c]
    i,k=r; j,l=c
    target=int(i==k and j==l)+2*int(len({i,k,j,l})==4)
    f.append(sum(X[a]*X[b] for a,b in pairs)-D*D*target)
    row=[0]*100
    for a,b in pairs:
        row[a]+=X[b]
        row[b]+=X[a]
    J.append(row)
    C=max(C,len(pairs))

columns=list(zip(*J))
beta=Fraction(max(abs(sum(m*x for m,x in zip(row,f))) for row in M),D**3)
eta=Fraction(max(sum(abs((D**2 if i==j else 0)-sum(m*q for m,q in zip(row,col))) for j,col in enumerate(columns)) for i,row in enumerate(M)),D**2)
mu=Fraction(max(sum(map(abs,row)) for row in M),D)
radius=Fraction(1,10**7)
L=eta+2*radius*C*mu
assert eta<Fraction(1,10**10)
assert beta<Fraction(1,10**10)
assert L<Fraction(1,1000)
assert beta+L*radius<radius
print('Certified a unique zero of the 100 coefficient equations in the stated box.')
print('beta < 1e-10; eta < 1e-10; contraction constant < 0.001; radius = 1e-7.')
