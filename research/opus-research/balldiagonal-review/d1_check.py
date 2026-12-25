"""Two-point inequality for d=1 in 60 digits, kernel from the method of images. Exploration, not proof."""
import mpmath as mp, random
mp.mp.dps=60; random.seed(3)
def p(t,x,y): return sum((-1)**k*mp.exp(-(y-((-1)**k*x+2*k))**2/(4*t)) for k in range(-14,15))/mp.sqrt(4*mp.pi*t)
def q(t,x,y): return p(t,x,y)/mp.cos(mp.pi*x/2)/mp.cos(mp.pi*y/2)
w=mp.inf;n=0
for _ in range(3000):
    f=lambda: random.choice([-1,1])*(1-mp.mpf(random.random())**3*mp.mpf('.999'))
    x,y=f(),f()
    if random.random()<.4: y=x+mp.mpf(random.gauss(0,1))/50
    if abs(x)>abs(y): x,y=y,x
    z=f() if random.random()<.5 else (x+y)/2+(y-x)*mp.mpf(random.random())**4*mp.mpf('1e-2')
    if max(abs(y),abs(z))>=1 or abs(z-y)>=abs(z-x): continue
    t=mp.mpf(random.choice(['.01','.03','.1','.3','1','2'])); n+=1
    g=(q(t,y,z)-q(t,x,z))/q(t,y,z); w=min(w,g)
print("d=1, 60 digits, strictly nearer:",n,"triples, min relative gap",mp.nstr(w,5))
