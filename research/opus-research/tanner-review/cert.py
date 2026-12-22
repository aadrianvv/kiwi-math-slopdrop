# referee's independent re-certification of (V1)-(V5): power-series derivatives, adaptive bisection in beta, own V4
from flint import arb,arb_series,ctx
ctx.prec=110
PI=arb.pi(); B=PI/3; S3=arb(3).sqrt()
def I(a,b):  # exact dyadic endpoints -> ball containing [a,b]
    return arb(a).union(arb(b))
def kq(b):
    d=B-b; s,C=b.sin(),b.cos(); k=2*d/(d+s*C); return d,s,C,k,1-k*s*s/3
def par(b):
    d,s,C,k,q=kq(b); r2=2/(2+C*C); K=k/r2; c=S3*q*s*(r2/2).sqrt(); return d,K,c,1-K/3-c,C*(r2/2).sqrt()
def Phi0(b):  # straight from (2.2) integrated, not from (3.3)
    d,K,c,l,b0=par(b); s,C=b.sin(),b.cos(); As=lambda x:(x/S3).asin(); r2=1-b0*b0
    return l*(b-As(s))+K/6*b0*r2*s*C+(1-K/3)*(1-b0)*d-c*((B-PI/6)-(b-As(s)))+K/6*b0*r2*d
def ser(f,x,n):
    ctx.cap=n; r=f(arb_series([x,1],n)); return r[n-1]
def cover(test,a,b,depth=0):
    try: good=test(I(a,b))
    except (ValueError,ZeroDivisionError): good=False     # inconclusive: bisect
    if good: return 1
    if depth>24: raise SystemExit("FAILED at %s"%a)
    m=(a+b)/2; return cover(test,a,m,depth+1)+cover(test,m,b,depth+1)
top=1.0471975511965979 ; assert arb(top)>B       # slightly above pi/3, so covers are complete
e=1/32
# V1: D = 3(U'+V'/k); U=q^2t^2/3, V=q^2(4s^2-t^2)k/3
def D(x):
    ctx.cap=2; X=arb_series([x,1],2); d,s,C,k,q=kq(X); t2=(s/C)*(s/C); E=q*q*(4*s*s-t2)*k; U=q*q*t2
    return U[1]+E[1]/k[0]
def Dtay(x):  # derivative of (D/beta-free) version: D as a series, coefficient 1
    ctx.cap=4; X=arb_series([x,1],4); d,s,C,k,q=kq(X); t2=(s/C)*(s/C); E=(q*q*(4*s*s-t2)*k).derivative(); U=(q*q*t2).derivative()
    return (U+E/k)
def D1(x): return Dtay(x)[1]
def Hs(x,n):   # D*k = polynomially regular at beta=pi/3 : D*k=U'k+E'
    ctx.cap=5; X=arb_series([x,1],5); d,s,C,k,q=kq(X); t2=(s/C)*(s/C); E=(q*q*(4*s*s-t2)*k).derivative(); U=(q*q*t2).derivative()
    return (U*k+E)[n]
print("V1 beta near 0  :",cover(lambda x:bool(D1(x)>0),0.0,e), "D(0)=",D(arb(0)))
print("V1 middle       :",cover(lambda x:bool(D(x)>0),e,1.0))
print("V1 near pi/3    :",cover(lambda x:bool(Hs(x,2)>0),1.0,top)," (kD)(pi/3),(kD)'(pi/3) =",Hs(B,0).str(5),Hs(B,1).str(5))
# V2
bs=0.337; print("kappa at",bs,par(arb(bs))[1].str(8),"(>2)")
assert par(arb(bs))[1]>2
print("V2 lam'<0 near pi/3:",cover(lambda x:bool(ser(lambda y:par(y)[3],x,2)<0),1.0,top),"lam(pi/3)=",par(B)[3].str(5))
print("V2 lam>0          :",cover(lambda x:bool(par(x)[3]>0),bs,1.0))
print("V2 lam>=-.005kappa:",cover(lambda x:bool(par(x)[3]+arb(5)/1000*par(x)[1]>0),0.0,bs))
# V3 : each branch of the positive parts separately
bt=0.348; assert par(arb(bt))[1]<2
def v3(x):
    d,K,c,l,b0=par(x); P=6*Phi0(x); z=arb(0)
    for lp in (l,z):
        G=lp+K/(9*S3)
        for t1 in (3*c/2-K/6,z):
            for lm in (-l,z):
                t=t1*2/(3*S3)+lm
                if not (PI*G<P and 4*B*G+B*t<P and 2*B*(G+t)<P): return False
    return bool(2*PI*K*arb("0.273")/6<P)
print("V3:",cover(v3,0.0,bt))
f5=lambda b:6*Phi0(b)-2*PI*par(b)[3]
print("V5 near pi/3:",cover(lambda x:bool(ser(f5,x,2)<0),1.0,top),"value there",f5(B).str(5))
print("V5:",cover(lambda x:bool(f5(x)>0) and bool(Phi0(x)>0),0.0,1.0))
# V4, in (beta0,t) cells, own mu enclosure: mu(K')=6Phi/K' at the root of (3.2) with lambda=0
hi=lambda x:arb(x.upper()); lo=lambda x:arb(x.lower())
def mu(K):
    K=arb(K); F=lambda b:(lambda d,s,C,k,q:q*q/3*((s/C)**2+(4*s*s-(s/C)**2)*k/K)-(1-K/3)**2)(*kq(b))
    a,b=arb(0),arb(1.04719755)
    for _ in range(80):
        m=arb(((a+b)/2).mid()); d,s,C,k,q=kq(m)
        if k>K or F(m)<0: a=m         # left of the admissible range or left of the root
        elif k<K and F(m)>0: b=m
        else: break
    assert (kq(b)[3]<K) and F(b)>0
    if not kq(a)[3]<K: raise SystemExit("mu bracket")
    x=I(a.lower(),b.upper()) if False else a.union(b); d,s,C,k,q=kq(x); r2=k/K; bb=(1-r2).sqrt()
    # Phi from (2.2), lambda=0, c=1-K/3
    c=1-K/3; T2=r2/(1-r2)*C*C; ch=1/(1+T2).sqrt(); As=lambda z:z-(z.sin()*ch).asin()
    P=K/6*bb*r2*s*C+c*(1-bb)*d-c*(As(B)-As(x))+K/6*bb*r2*d
    return hi(6*P/K)
NM=1200; MU=[mu(arb(2)*i/NM) for i in range(1,NM+1)]; assert all(x.is_finite() for x in MU)
print("mu(2/1200), mu(1), mu(2) =",MU[0].str(8),MU[NM//2-1].str(8),MU[-1].str(8),"; 1/6 =",.1666667)
N=1000; worst=arb(0); W=None; und=0
bp=[arb(top)*(N-i)/N for i in range(N)]+[arb(0)]
for i in range(N):
    Kh=hi(par(bp[i+1])[1]); Kh=Kh if Kh<3 else arb(3)
    if i<2: j=8*S3/27
    else:
        d,K,c,l,b0=par(bp[i]); j=(24*Phi0(bp[i])-4*PI*l)/K
    j=lo(j); assert j.is_finite()
    for m in range(N):
        t0,t1=arb(m)/N,arb(m+1)/N; r3=(1-t0*t0)*(1-t0*t0).sqrt()
        if 2*B*r3<j: break
        am=(1-t1).sqrt()/((1+t1)*(1+t1).sqrt()); L1=lo(1/Kh); L2=lo(am*(1/Kh-(1-t0)/3)+arb(1)/3)
        if L2<L1: L=L2
        elif L1<=L2: L=L1
        else: und+=1; L=arb(min(L1.lower(),L2.lower()))
        Kp=hi(1/L)
        if Kp<2:
            idx=int(float((Kp*NM/2).mid()))-1; idx=max(idx,0)
            while idx<NM and not arb(2)*(idx+1)/NM>=Kp: idx+=1
            M=MU[idx]
        else:
            ex=hi(arb(1)/3-1/Kp); ex=ex if ex>0 else arb(0); M=2*PI*(1/(9*S3)+ex)
        r=3*r3*M/j
        if not r<1: raise SystemExit("V4 FAILED %d %d"%(i,m))
        if r>worst: worst=arb(r.mid()); W=(Kh.str(5),t0.str(5),Kp.str(5))
print("V4 ok, worst certified ratio",worst.str(8),"at kappa,t,kappa' =",W,"undecided minima",und)
