"""Independent test of the statement of Lemma 2 (p=3, ellipsoidal/paraboloid sections would couple modes; here the round
case, where u_n(r)=r^(-1/2)I_{n+1/2}(sqrt(lam) r)/I_{n+1/2}(sqrt(lam))) and of the case r0<1/2 of the weights.
Prints log|u_n(T)| - n log T over (1+T sqrt|lam|): should stay bounded."""
from mpmath import mp,mpf,mpc,besseli,sqrt,log,exp,nstr
mp.dps=30
mx=0
for n in(0,5,20,60):
  for L in(mpf('.01'),1,25,900):
    for a in(0,2,3.0):
      l=L*exp(1j*mpf(a)); r=sqrt(l)
      for T in(2,8,40):
        u=besseli(n+.5,r*T)/besseli(n+.5,r)/sqrt(mpf(T))
        mx=max(mx,float((log(abs(u))-n*log(T))/(1+T*abs(r))))
print("round p=3: max of (log|u_n(T)|-n log T)/(1+T sqrt|lam|) =",mx)
r0=mpf('.1')
print("weights, T=2, r0=0.1: 4T/r0=%s > 8T=%s : Lemma 1 as stated does not dominate Sigma(r0)"%(nstr(8/r0,4),16))
