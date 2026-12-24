from fractions import Fraction as F
def leg(x):
 a,b=1,x
 for k in range(2,13):a,b=b,((2*k-1)*x*b-(k-1)*a)/k
 return a,b
nodes='12523340851146891547 36783149899818019375 58731795428661744730 76990267419430468704 90411725637047485668 98156063424671925069'.split()
wt='24914704581340278500 23349253653835480876 20316742672306592175 16007832854334622633 10693932599531843096 04717533638651182719'.split()
for xx,ww in zip(nodes,wt):
 x,w=F(int(xx),10**20),F(int(ww),10**20)
 a,b=x-F(1,10**20),x+F(1,10**20)
 assert leg(a)[1]*leg(b)[1]<0
 for i in range(60):
  c=(a+b)/2
  if leg(a)[1]*leg(c)[1]<0:b=c
  else:a=c
 z=abs(leg(a)[0]); eps=121*(b-a)
 assert w-F(1,10**20)<2*(1-b*b)/(144*(z+eps)**2)<=2*(1-a*a)/(144*(z-eps)**2)<w+F(1,10**20)
