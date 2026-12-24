# The axis slab is the unique best one-plane cut for the fixed-size cube moment

Let \(K=[0,1]^3\) and \(\mu=\mathcal H^2|_{\partial K}/6\). Among all proper one-plane cuts \(P=K\cap H^{-}\) with \(\mu(P)>0\), the minimum of
\[
       \frac{-\log\mu(P)}{3-V_2(P)}
\]
is \(\theta_s=0.6924197325\ldots\), attained only, up to cube symmetry, by the slab \(P=\{x\le t_s\}\) with \(t_s=(2/\theta_s-1)/4=0.4721053597\ldots\). The exact defining equation is
\[
         5\theta_s/2-1-\log(3\theta_s)=0,\qquad
                   2/3<\theta_s<\log2.
\]
This determines the extremum within one-plane cuts and improves the simple slab upper bound on the [unrestricted fixed-size endpoint](random-polytope-wall-surface-upper-moment-domain.md) to a classification of one-cut candidates. It does **not** show that arbitrary convex competitors reduce to one-plane cuts, nor determine the untruncated fixed-size critical pressure.

## 1. An old-wall/section inequality

Let \(A\) be the retained original wall area and \(B\) the section area. For every nonaxis interior cut with \(B\le1\),
\[
            \min(A,6-A)\le C B,\qquad C=\sqrt2+1/2.             \tag{1}
\]
The sharp constant is attained by \(x+y\le1/\sqrt2\), for which \(B=1\). Reflect and permute the cube coordinates so the normal is proportional to \((1,r,q)\) with \(0\le q\le r\le1\), and centrally reflect/complement if necessary so the retained low-side cap \(x+r y+q z\le t\) has \(t\le(1+r+q)/2\); its wall area is the smaller one. Write \(K_0=\sqrt{1+r^2+q^2}\) and \(F_{a,b}(t)=|\{(x,y)\in[0,1]^2:a x+b y\le t\}|\).

For positive \(r,q\), the ratio \(A/B\) is nondecreasing in \(t\). If the coordinate coefficient is \(a_i\), the areas on coordinate walls 0 and 1 are \(F_{-i}(t)\), \(F_{-i}(t-a_i)\), with \(F_{-i}\) the corresponding two-coordinate CDF. Their difference is \(a_i B/K_0\) by constant-vector flux, equivalently by projection of the cut plane. Thus their sum divided by \(B\) is \(a_i(1+R_i)/(K_0(1-R_i))\) for \(R_i=F_{-i}(t-a_i)/F_{-i}(t)\). The positive portion of \(F_{a,b}\) is log-concave: for \(a\ge b>0\) its pieces are \(t^2/(2ab)\), \((t-b/2)/a\), \(1-(a+b-t)^2/(2ab)\), and \(1\), on the intervals separated by \(0,b,a,a+b\); each is log-concave with matching log derivatives. Consequently \(R_i\) is nondecreasing (and is zero before its numerator's positivity threshold). Summing establishes the ratio claim.

The section formula with \(m=r+q\) and \(p=rq\) is
\[
              B=K_0[F_{r,q}(t)-F_{r,q}(t-1)] .               \tag{2}
\]
The midpoint section is greater than 1 for a nonaxis cut. When \(m\le1\), it has area \(K_0>1\). For \(m>1\) put \(k=m-1\) and \(\delta=1-1/K_0\); the midpoint area is \(K_0(1-k^2/(4p))\). Here \(p\ge k\) follows from \((1-r)(1-q)\ge0\), and at fixed \(k\) the product \(p\delta\) is increasing in \(p\): its derivative is \(\delta-p/K_0^3\ge (K_0-1)^2(2K_0+1)/(2K_0^3)>0\) since \(p\le(K_0^2-1)/2\). Hence \(p\delta\ge k f(k)\), \(f(k)=1-1/\sqrt{2+k^2}>1/4\). It follows that \(p\delta>k^2/4\). Thus every low side with \(B<1\) has a later low-side section of area 1, and by monotonicity of \(A/B\), it suffices to show \(A\le C\) at every low-side section with \(B=1\).

If \(q=0<r\), the only such low-side height is \(t=r/K_0<r\), by \(B=K_0t/r\) for \(0<t\le r\) and its plateau \(K_0>1\) from \(r\) to the midpoint. Here \(A=t/r+t+t^2/r\) and \(A/B=(1+r+t)/K_0\) increases before the crossing. At the crossing \(A=(1+r)/K_0+r/K_0^2\le C\), with equality for \(r=1\). Assume \(q>0\) in the remaining cases. At \(B=1\), the flux formula gives
\[
        A=\frac{1+r+q}{K_0}+2\sum_i A_i^+ ,
\]
where \(A_i^+\) are the areas on the three upper coordinate walls.

**No upper wall: \(t\le q\).** Then \(A=(1+r+q)/K_0\le\sqrt3<C\).

**One upper wall: \(q\le t\le r\).** Equation (2) gives \(t=q/2+r/K_0\), and the upper-wall area is \((t-q)^2/(2r)\). Thus
\[
           A=\frac{1+r}{K_0}+\frac r{K_0^2}+\frac{q^2}{4r}
                       \le C .                              \tag{3}
\]
For the inequality note that \(\sqrt2-(1+r)/K_0\ge q^2/(3\sqrt2)\), since the difference of squares has numerator \((1-r)^2+2q^2\), and \(K_0^2\le3\). On the other hand
\[
 \frac r{K_0^2}+\frac{q^2}{4r}-\frac12
   =\frac{q^2((1-r)^2+q^2)-2r(1-r)^2}{4rK_0^2}
   \le \frac{q^4}{4rK_0^2}\le\frac{q^2}{8},
\]
using \(q^2\le2r\), \(q\le r\) and \(r/K_0^2\le1/2\). This proof of (3) also holds algebraically for \(0<r\le\sqrt2\), \(0\le q\le r\), \(K_0^2\le3\).

**Two upper walls: \(r\le t\le1\).** The plateau range \(t\ge m\) would give \(B=K_0>1\), so let \(u=m-t\), \(0\le u\le q\). Then \(u^2=2rq\delta\), where \(\delta=1-1/K_0\), and the doubled upper-wall areas sum to \((q-u)^2/q+(r-u)^2/r\). Put \(z=q/r\ge2\delta\). It follows that
\[
 A=(1-\delta)+
  \frac{\sqrt{\delta(2-\delta)}}{(1-\delta)\sqrt{1+z^2}}
       \big[(1+z)(2+\delta)-4\sqrt{2\delta z}\big].
\]
For fixed \(\delta\), the derivative in \(z\) of the bracket divided by \(\sqrt{1+z^2}\) has sign of
\((1-z)[2+\delta-2\sqrt{2\delta}(1+z)/\sqrt z]\). On \(2\delta\le z\le1\) the square bracket is nondecreasing, so the extended-interval maximum is at \(z=2\delta\) or \(z=1\). At the former \(u=q\) and the expression is (3), algebraically valid even if the implied \(r>1\), since \(K_0^2\le3\) implies \(r\le\sqrt2\). At \(z=1\), put \(x=\sqrt{2\delta}\le1\). Then
\[
 A=1-\frac{x^2}{2}
    +\frac{x\sqrt{1-x^2/4}(2-x)^2}{\sqrt2(1-x^2/2)}
 \le 1-\frac{x^2}{2}+\frac{x(2-x)^2}{\sqrt2(1-x^2/2)}
 \le C .
\]
For the last inequality, multiply the difference from \(C\) by \(\sqrt2(1-x^2/2)\). The result is
\[
 (1-x)\big[(1+\sqrt2/4)(1-x)^2+1-3\sqrt2/4+\sqrt2 x^3/4\big]\ge0 .
\]
Indeed \(3\sqrt2/4-1<1/14\); for \(x\le 2/3\) the first square term is at least \(1/9\), and for \(x\ge 2/3\) the cubic term is at least \(2/27\).

**Three upper walls: \(1\le t\le(1+m)/2\).** Write \(k=m-1>0,\ u=m-t,\ v=t-1\), so \(u\ge v\ge0\), \(u+v=k\). Here (2) gives \(u^2+v^2=2p\delta\), and the doubled upper-wall areas sum to \(v^2/p+(q-u)^2/q+(r-u)^2/r\). Indeed \(0\le v\le q,\ 0\le q-u\le q,\ 0\le r-u\le r\), so they are elementary triangle areas. The total simplifies to
\[
                    A=3-(u-v)(2-k^2/(2p)).
\]
As at the midpoint calculation \(p\delta\ge k f(k)\) and \(p\ge k\). Feasibility \(2p\delta\le k^2\) gives \(2f(k)\le k\), hence \(k>3/4\) because \(2f-k\) strictly decreases and \(f(3/4)=1-4/\sqrt{41}>3/8\). The function \(f\) is convex on \([3/4,1]\) with \(f'(3/4)=48/(41\sqrt{41})>1/6\), yielding \(f(k)\ge k/6+1/4\). Therefore \((u-v)^2=4p\delta-k^2\ge k-k^2/3\ge9/16\). The other factor is at least \(3/2\) (use \(p\ge k,\ k\le1\)), so \(A\le15/8<C\). This completes (1).

## 2. Comparing the logarithmic ratio

For an axis slab the old area \(A=1+4t\), section area \(B=1\), and loss \(D=(5-A)/2\). Its ratio \(2\log(6/A)/(5-A)\) is minimized at a unique \(a_s\in(1,3)\), since the sign of its derivative is the sign of \(\log(6/A)-(5-A)/A\), strictly increasing on \([1,5)\) and positive at 3. Thus \(\theta_s=2/a_s\in(2/3,\log2)\), giving the asserted equation and unique height.

For a general interior cut \(D=(6-A-B)/2>0\) and the necessary inequality is \(\Phi(A,B)=\theta_s D+\log(A/6)\le0\). If \(B\ge1\), then \(\Phi\le\theta_s(5-A)/2+\log(A/6)\le0\), because the latter concave function has maximum 0 at \(a_s\). Equality requires \(B=1\) and \(A=a_s\). For a nonaxis section of area 1, (1) excludes this: \(C<a_s=2/\theta_s<3\).

If \(B<1\) and \(A\le3\), then (1) gives \(B\ge A/C\), so
\[
 \Phi(A,B)\le3\theta_s-\theta_s(1+1/C)A/2+\log(A/6)
          \le\theta_s/2-\log(1+1/C)<0 .
\]
The second inequality maximizes the right-hand expression over \(A>0\) and uses the equation for \(\theta_s\). The last follows from \(1+1/C>3/2\), \(\log(3/2)\ge2/5\) (from \(\log(1+x)\ge2x/(2+x)\)), and \(\theta_s<\log2<25/36\). The last simple bound on \(\log2\) follows by bounding the tail of \(2\operatorname{atanh}(1/3)\) by a geometric series after the first term.

If \(B<1\) and \(A>3\), put \(u=6-A>0\). Then \(\Phi\le u[\theta_s(1-1/C)/2-1/6]<0\) by \(B\ge u/C\) and \(\log(1-u/6)\le-u/6\). For the strict sign use \(\theta_s<25/36<C/[3(C-1)]\), since \(C<25/13\). Finally a tangent cut of positive wall measure is a full facet, with ratio \(\log6/2>\theta_s\); other lower-dimensional cuts have zero wall measure. This proves the claimed classification. \(\square\)

**Literature scope.** Central cube sections (e.g. [König–Koldobsky](https://arxiv.org/abs/1806.08659)) and the relative perimeter profile at fixed *volume* (e.g. [Milman](https://doi.org/10.1002/cpa.70020)) concern different observables; the wall-trace/section inequality (1) is what is needed for this particular fixed-size moment computation. Initial targeted searches did not locate it.
