from fractions import Fraction as Q
D=1000
R0=946
H=Q(1,16); Z=Q(0); O=Q(1)
qs=[k*H for k in range(17)]
lo0="2.020678616 1.857394316 1.705610639 1.566677383 1.441893365 1.332601324 1.240206775 1.166214264 1.112195015 1.079745203 1.07048293 1.08594323 1.127479482 1.196043012 1.292004175 1.414621249 1.561348186"
hi0="2.020678616 1.85776566 1.706199194 1.567384225 1.44263525 1.333311276 1.240859483 1.166789225 1.112687132 1.080218938 1.070987279 1.086518754 1.128117149 1.196748863 1.292691465 1.41525172 1.56172406"
lo=[Q(x)-Q(1,100000) for x in lo0.split()]
hi=[Q(x)+Q(1,100000) for x in hi0.split()]
mass=[(16*(hi[i+2]-lo[i+1]) if i<15 else Q(345,100))-(16*(lo[i]-hi[i-1]) if i else -4*hi[0]/3) for i in range(16)]
def geom(l,u,a,b):
    # Upper bound on integral of the secant Green kernel over [a,b] subset [l,u].
    return min(H*H/8,(b-a)*H/4,(b-a)*((a+b)/2-l),(b-a)*(u-(a+b)/2))
def qmax(f,g,a,b):
    x=max(a,min(b,f/(2*g)))
    return max(0,x*(f-g*x))
def anchor(r):
    e=1-r
    P=r*r+2*r+3
    vals=[]
    errs=[]
    for q in qs:
        x=q/r
        vals.append(Q(10,3)*x**3*(r+2-P*x/2) if q<=r else Q(5,3)*(1-q)**3*(1+q)/(e*e))
    for l,u in zip(qs,qs[1:]):
        v=Z
        if l<r:
            b=min(u,r)
            v+=20/r**2*qmax(r+2,P,l/r,b/r)*geom(l,u,l,b)
        if u>r:
            a=max(l,r); t=(1-a)/e
            v+=20/e*t*(1-e*t)*geom(l,u,a,u)
        errs.append(v)
    return vals,errs
def bent(r,s):
    t=1-s; p=r*s
    r3=r**3
    left1=1+2*s;left2=1+2*s+3*s*s
    right1=2+8*t;right2=t*(1+3*t)
    vals=[];errs=[]
    for q in qs:
        if q>=r:
            vals.append(Z)
        elif q<=p:
            vals.append(Z if not p else Q(10,3)*s/r*(q/p)**3*(left1-left2*(q/p)/2))
        else:
            v=(r-q)/(r*t); vals.append(Q(5,3)*t/r*v*v*(6-right1*v+right2*v*v))
    for l,u in zip(qs,qs[1:]):
        v=Z
        if l<p:
            b=min(u,p)
            v+=20/(r3*s)*qmax(left1,left2,l/p,b/p)*geom(l,u,l,b)
        if u>p and l<r:
            a=max(l,p); b=min(u,r)
            g=(r-b)/(r*t); j=(r-a)/(r*t)
            G=lambda x:12-6*right1*x+12*right2*x*x
            v+=Q(5,3)/(r3*t)*max(0,G(g),G(j))*geom(l,u,a,b)
        errs.append(v)
    return vals,errs
def cert(W,E):
    C=[16*W[1]]+[16*(W[i-1]-2*W[i]+W[i+1]) for i in range(1,16)]+[16*W[15]]
    return sum(c*(l if c>=0 else u) for c,l,u in zip(C,lo,hi))-sum(x*y for x,y in zip(E,mass))
best=(Q(100),None,None)
for ir in range(R0,D+1):
    r=Q(ir,D); h=(1-r)/r
    A,EA=anchor(r)
    for js in range(D+1):
        s=Q(js,D); t=1-s
        if not t:
            W,E=A,EA
        else:
            B,EB=bent(r,s)
            W=[(h*a+t*b)/(h+t) for a,b in zip(A,B)]
            E=[(h*a+t*b)/(h+t) for a,b in zip(EA,EB)]
        b=cert(W,E)
        # Exact simple bound on the entire center net, before subtracting parameter Lipschitz error.
        assert b>=Q(249,100),(r,s,float(b))
        if b<best[0]: best=b,r,s
    if ir%4==0 or ir==D: print(ir, float(best[0]),str(best[1]),str(best[2]),flush=True)
print("PASS", (D-R0+1)*(D+1), float(best[0]), str(best[1]),str(best[2]))
