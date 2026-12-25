"""Exact (sympy) check of formulas (3)-(5) and Lemma 2 of balldiagonal/PROOF.md, with G0,G1 free symbols.
n = e1; mu and z_perp in the span of e2,e3 (no loss: only two vectors orthogonal to n occur)."""
import sympy as sp
a,l,G0,G1,m,u,v,s=sp.symbols('a l G0 G1 m u v s',real=True)
n=sp.Matrix([1,0,0]); mu=sp.Matrix([0,m,0]); z=sp.Matrix([a+s,u,v])
X=(a-l/2)*n+mu; Y=(a+l/2)*n+mu; b=-G0*X; bp=-G1*Y; M=(X+Y)/2
P=sp.eye(3)-n*n.T
dn=P*(bp-b)/l
ds=-(b+bp).dot(n)/2+(z-M).dot(dn); da=(b+bp).dot(n)/2+M.dot(dn)
q0=X.dot(X); q1=Y.dot(Y)
Z=lambda e: sp.simplify(sp.together(sp.expand(e)))==0
assert Z(q1-q0-2*a*l) and Z((z-X).dot(z-X)-(z-Y).dot(z-Y)-2*l*s)
assert Z(da+a*((G0+G1)/2+(G1-G0)/(q1-q0)*(l**2/2+2*m**2)))
# ds/dt = a(G0 p0-G1 p1)/(p0-p1) + (G1-G0)/l * [ slack1 + slack2 + slack3 ]
p0=1-q0; p1=1-q1
slack=((1-a**2)-(u**2+v**2))/2 + ((u-m)**2+v**2)/2 + l**2/8
assert Z(ds-a*(G0*p0-G1*p1)/(p0-p1)-(G1-G0)/l*slack)
print("identities ok: ds/dt = a(G0p0-G1p1)/(p0-p1) + (G1-G0)/l*[(1-a^2-|z_perp|^2)/2 + |z_perp-mu|^2/2 + l^2/8]")
# Ito: second directional derivative of V/|V| along V vanishes; first kills V; mirror noise parallel to n
V=sp.Matrix(sp.symbols('V1:4',positive=True)); r=sp.sqrt(V.dot(V)); N=V/r
for i in range(3):
    g=sp.Matrix([sp.diff(N[i],w) for w in V]); H=sp.hessian(N[i],list(V))
    assert sp.simplify(g.dot(N))==0 and sp.simplify((N.T*H*N)[0])==0
print("Ito ok: n has no martingale part and no second-order correction")
