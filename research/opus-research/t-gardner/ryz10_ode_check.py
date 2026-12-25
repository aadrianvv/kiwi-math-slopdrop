from sympy import *
s=symbols('s',positive=True); a,b=symbols('a b')
L=lambda y: s**2*(1-s**2)**2*diff(y,s,2)+s*(1-s**2)*(4-13*s**2)*diff(y,s)+(2-25*s**2+35*s**4)*y
for A,B in [(-1,-2),(-2,-Rational(3,2)),(-1,-Rational(3,2)),(-2,-2),(-2,-Rational(5,2)),(-1,-3)]:
  print(A,B,simplify(L(s**A*(1-s**2)**B)/(s**A*(1-s**2)**B)))
# series
c=[Rational(1)]
def ser(N):
  # y=sum c_k s^(2k), Ly=2
  c=[]
  for k in range(N):
    r=2*k
    d=r*(r-1)+4*r+2
    t=2 if k==0 else 0
    if k>=1:
      q=2*(k-1); t-= c[k-1]*(-2*q*(q-1)-17*q-25)
    if k>=2:
      q=2*(k-2); t-= c[k-2]*(q*(q-1)+13*q+35)
    c.append(Rational(t,1)/d)
  return c
print(ser(10))
C=ser(400); print([float(C[k]/ (k+1)) for k in (10,50,100,399)])
