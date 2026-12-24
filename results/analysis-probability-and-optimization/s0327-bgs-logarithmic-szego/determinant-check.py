"""Exact check of the claimed determinant formula on the first seven multiples of 3.
Run: python verify-K0082.py (requires SymPy). The manuscript contains a proof for all j."""
import sympy as s
coeff={0:s.Rational(9,2),1:s.Rational(-7,2),-1:s.Rational(-7,2),2:1,-2:1}
for j in range(1,8):
    n=3*j
    D=s.Matrix(n,n,lambda i,k:coeff.get(i-k,0)).det(method='domain-ge')
    expected=s.Rational(8,9)+(-1)**j*s.Rational(1,9)*s.Rational(1,2)**n
    assert D==expected,(n,D,expected)
    print(n,D)
print("Exact determinant checks passed")
