# 3-adic valuations of S(T)/(T-D)-type values: Z_l(h), h^2=3/(n+2), via exact rational S
from fractions import Fraction
def v3(q):
    a,b=q.numerator,q.denominator;v=0
    while a%3==0:a//=3;v+=1
    while b%3==0:b//=3;v-=1
    return v
def S(l,n):
    D=n+2;j=l//2;y=Fraction(3,D);t=Fraction(1);s=Fraction(1);lam2=n-2
    for i in range(j):
        # 2F1(-j, j+lam+ (l%2); 1/2+(l%2); y)
        t*=Fraction((i-j)*(2*(j+i+(l%2))+lam2),2)/(Fraction(2*i+1+2*(l%2),2)*(i+1))*y
        s+=t
    return s
if __name__=="__main__":
  for n in range(3,24):
      odd=[];ev=[];z=[]
      for l in range(0,130):
          s=S(l,n)
          if s==0:z.append(l);continue
          (odd if l%2 else ev).append(v3(s))
      print(n,'zeros',z,'even v3 range',min(ev),max(ev),'odd v3 range',min(odd),max(odd), odd[:14])
