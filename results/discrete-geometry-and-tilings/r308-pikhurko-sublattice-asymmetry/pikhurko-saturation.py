"""Exact interval cover for the short-dimensional saturation lemma.

Run with Python 3; no dependencies. Endpoints represent multiples of 1/R.
All intervals are closed and all rounding is outward. This file only proves
the lemma with the hypotheses in the accompanying manuscript, not the
geometric reductions or the wide-facet or polygon conclusions.
"""
from fractions import Fraction as F

R = 1 << 30

def up(a, b):
    return -((-a)//b)

def saturation(d, ell, index):
    N = d + 1
    L = ell
    for _ in range(d - 1):
        L *= L + 1
    B = L * (L + 2)
    hmax = F(N, B)
    # First d variables b; next d variables gamma.
    low = [0]*d + [-R]*d
    high = [up(R, ell+1)]*(2*d)
    low[index] = (L+2-N)*R//(L*(N+1))
    high[index] = up(d*R, d*(ell+1)+ell)
    sums = ((0, R//ell - up(N*R, B), up(R,ell) - R//(L*(L+1))),
            (d, (-d*R)//B, up(R,B)))

    def product_bound(u):
        # Majorizer: inductively imposed coordinate caps + product-sum.
        rem = p = F(1,ell)
        for j in range(d-1):
            z = min(F(u[j],R), rem/(1+p))
            if z <= 0:
                return False
            p *= z
            rem -= z
        return B*p*(rem-hmax) <= (N+1)*F(u[index],R)

    def rejected(a,u):
        if any(x>y for x,y in zip(a,u)):
            return True
        sj = [F(0)]
        rem = p = F(1,ell)
        for j in range(index+1):
            x = F(a[j],R)
            p *= x
            rem -= x
            sj.append(rem-p)
        if d*sj[-1]+sj[-2] < F(a[index],R):
            return True
        return not product_bound(u)

    # Every p/r in this list is tested only if available on the whole box.
    angles = [(0,1),(-1,d),(1,1),(1,2),(3,4),(1,4),(1,8),
              (3,8),(5,8),(7,8)]
    if d == 3 and ell == 1:
        angles += [(9,8),(5,4),(3,2),(7,4),(2,1),(5,2),(3,1),
                   (4,1),(5,1),(6,1),(7,1),(8,1),(10,1),(12,1),
                   (16,1),(24,1),(-1,2),(-5,8),(-3,4),(-1,1),
                   (-5,4),(-3,2),(-2,1),(-3,1)]

    def tighten(a,u):
        for j in range(1,d):
            u[j] = min(u[j],u[j-1])
        for j in range(d-2,-1,-1):
            a[j] = max(a[j],a[j+1])
        i = index
        a[i] = a[i+d] = max(a[i],a[i+d])
        u[i] = u[i+d] = min(u[i],u[i+d])
        for j in range(d):
            u[j+d] = min(u[j+d],u[j])
            a[j+d] = max(a[j+d],-d*u[j])
        for offset,lower,upper in sums:
            low_sum = sum(a[offset:offset+d])
            high_sum = sum(u[offset:offset+d])
            for j in range(offset,offset+d):
                x,y = a[j],u[j]
                a[j] = max(x,lower-high_sum+y)
                u[j] = min(y,upper-low_sum+x)
        if rejected(a,u):
            return True
        # The crossing product also gives optional coordinate lower bounds.
        for j in range(min(4,d-1)):
            lo,hi = a[j],u[j]
            saved = u[j]
            for _ in range(9):
                if lo+1 >= hi:
                    break
                mid = (lo+hi)//2
                u[j] = mid
                if product_bound(u):
                    hi = mid
                else:
                    lo = mid
            a[j] = lo
            u[j] = saved

        hlow = max(R//(L*(L+1)), R//ell-sum(u[:d]))
        glo,ghi = sum(a[d:]),sum(u[d:])
        for p,r in angles:
            usual = -r <= d*p and p <= r
            if not usual:
                if p>0 and p*(R-B*glo) > r*B*hlow:
                    continue
                if p<0 and (-p)*(d*R+B*ghi) > r*B*hlow:
                    continue
            for q in range(1,17):
                m = 1 + ell*q
                c = p*(m-1)
                bounds = []
                for j in range(d):
                    term = r*m*a[j]-c*(u[d+j] if c>=0 else a[d+j])
                    y = (term-1)//(r*R)
                    bounds.append(max(0,y) if usual else y)
                k = q-sum(bounds)
                if k<=0:
                    return True
                for j in range(d):
                    cap = r*R*(k+bounds[j])
                    u[j] = min(u[j],up(cap+c*(u[d+j] if c>=0 else a[d+j]),r*m))
                    if c>0:
                        a[d+j] = max(a[d+j], (r*m*a[j]-cap)//c)
                    elif c<0:
                        u[d+j] = min(u[d+j], up(cap-r*m*a[j],-c))
        return rejected(a,u)

    def cover(a,u,depth):
        for _ in range(7):
            old = (a[:],u[:])
            if tighten(a,u):
                return 1
            if old == (a,u):
                break
        j = max(range(2*d), key=lambda k: (u[k]-a[k])*(3 if k<d else 1))
        if u[j]-a[j] <= 1 or depth>64:
            raise ArithmeticError(("unresolved",d,ell,index,a,u))
        mid = (u[j]+a[j])//2
        a1,u2 = a[:],u[:]
        a1[j]=mid
        u2[j]=mid
        return 1+cover(a1,u[:],depth+1)+cover(a[:],u2,depth+1)

    return cover(low,high,0)

if __name__ == "__main__":
    for d in range(3,8):
        for ell in range(1,13):
            print(d,ell,[saturation(d,ell,i) for i in range(d)],flush=True)
