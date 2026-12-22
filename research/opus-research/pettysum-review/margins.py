# exact/ball checks of the numerical constants in PROOF.md (Lemma 2, section 3)
from flint import arb, ctx
ctx.prec=100
h=lambda c:(1-arb(1)/c).sqrt()
f=lambda c:arb(c)**2*(h(c)+h(c+1))**3/(1+h(c+1))**2
print('Lemma 2 bound c=2..6:',[f(c).str(6,radius=False) for c in range(2,7)])
def direct(c,b):   # zeta^2 with the worst r = w/sqrt2, directly
    w,w1=1-h(c),1-h(c+1); G=((h(c)**2+h(c+1)**2)/2).sqrt(); return (1-G)**2-w*w/2-w1*w1*(b-1)/(2*b)
print('zeta^2>0 at beta=4 (c=2), 5 (c=3..400):',bool(direct(2,4)>0),all(bool(direct(c,5)>0) for c in range(3,401)),'; c=2, beta=5:',direct(2,5).str(5,radius=False))
R=arb('0.0375'); print('c=8 step:',((2+2*arb(3).sqrt())*R-6*R*R).str(8,radius=False),'< 0.2; constant',(arb(1)/2+arb(2)/3/(2+2*arb(3).sqrt())).str(8,radius=False),'> 0.622')
print('R-bound bracket >=',(arb(3).sqrt()+arb(5)/3-arb(1)/9).str(8,radius=False),'vs 2sqrt2',(2*arb(2).sqrt()).str(8,radius=False))
# reduction: brute-force the integer bookkeeping
B0={2:5,3:3,4:4,6:6}; n=0
for a in range(1,121):
    for b in range(a+1,1500):
        c=b//(a+1)+1; be=b-(c-1)*(a+1); al=a+1-be; b0=B0.get(c,3 if c%2 else 6); a0={2:0,3:0,4:-1,6:-3}.get(c,0 if c%2 else -3)
        l,bp=divmod(be,b0); k=al-l*a0; assert c>=2 and al>=1 and k>=1 and bp<=(4 if c==2 else 5)
        A=k+l*(a0+b0); Bd=k*(c-1)+l*(a0*(c-1)+b0*c); assert (A+bp,Bd+bp*c)==(a+1,b); n+=1
print('bookkeeping ok for',n,'pairs')
