"""Convention check: exact_check() compares with the integers C^d_{r,i}.
Numerical evidence (NOT proof) for the open phase claims in STATUS.md.  Uses Arb for H_r, then floats.
(1) phase criterion: max over negative samples x above the first positive sample x+ of |sin|*h(x)/h(x+)  (needs >=1)
(2) omega_r(s)=Im H_r'/H_r is decreasing on [0,(d-1)/2]  (checked on a 1/4-grid)."""
from flint import acb, arb, acb_series, ctx
def series(d,x,N):
    ctx.cap=N; ap=arb(d+1)/2
    z=acb_series([acb(x),acb(1)],prec=N); A=acb_series([acb(ap)],prec=N)
    return ((A+z).lgamma()+(A-z).lgamma()+z*acb(0,1)*acb.pi()).exp().coeffs()
def crit(d,rs):
    ctx.prec=600+16*d; a=((d-1)/2)%1; ap=(d+1)/2; L=int((d-1)/2-a)+1
    xs=[a+i for i in range(L)]; T=[series(d,arb(x),d+1) for x in xs]; worst=(9e9,)
    for r in rs:
        if (d-r)%2==0 or d-r<5 or r<1: continue  # r=d-3 has no positive interior sample
        # series() returns c_r(x)=H_r(x)/r! (the i*pi term is built from x+z), and C^d_{r,i}=Im(e c_r)/pi
        e=[acb(1),acb(0,-1),acb(-1),acb(0,1)][(d-1)%4]  # exp(-i pi (d-1)/2)
        H=[c[r]*e for c in T]; sg=1 if H[-1].imag>0 else -1
        b=[float(sg*h.imag/abs(h)) for h in H]; i=L-1
        # signs from the balls (floats can underflow far outside the largest root)
        while (sg*H[i].imag)>0: i-=1
        assert (sg*H[i].imag)<=0, "sign undecided"
        j=i
        while j>=0 and b[j]<=0: j-=1
        if j<0: continue
        g=1.; best=0
        for q in range(j+1,i+1): t=xs[q]; g*=(ap+t-1)/(ap-t); best=max(best,-b[q]*g)
        worst=min(worst,(round(best,3),d,r))
    return worst
def omega(d):
    ctx.prec=300+7*d; prev=None; bad=0
    for i in range(0,2*(d-1)+1):
        c=series(d,arb(i)/4,d+1); w=[(c[r+1]/c[r]).imag*(r+1) for r in range(1,d)]
        if prev: bad+=sum(1 for u,v in zip(w,prev) if not u<v)
        prev=w
    return bad
def exact_check():
    from flint import fmpz_poly
    for d,r in ((12,7),(10,3),(13,6)):
        ctx.prec=800; a=((d-1)/2)%1; L=int((d-1)/2-a)+1; xs=[a+k for k in range(L)]
        for k,x in enumerate(xs):
            i=int(round(x+(d-1)/2)); p=fmpz_poly([1])
            for t in range(d): p*=fmpz_poly([i-t,1])
            e=[acb(1),acb(0,-1),acb(-1),acb(0,1)][(d-1)%4]
            c=series(d,arb(x),d+1)[r]*e                  # C^d_{r,i} = Im(e c_r)/pi
            assert abs(float(c.imag/arb.pi())-int(p[r]))<1e-6*(1+abs(int(p[r]))), (d,r,x)
    print("convention check against exact C^d_{r,i}: ok")
if __name__=="__main__":
    exact_check()
    W=sorted(crit(d,range(1,d-4)) for d in range(6,61)); print("criterion, all odd gaps, 6<=d<=60, smallest values:",W[:4])
    for d in (120,200,300): print("criterion d=%d all r:"%d,crit(d,range(1,d-4)))
    print("omega monotonicity violations, 3<=d<=30:",sum(omega(d) for d in range(3,31)))
