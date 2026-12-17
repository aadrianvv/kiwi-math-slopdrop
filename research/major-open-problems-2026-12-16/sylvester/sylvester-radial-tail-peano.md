# Exact Peano-kernel tail certificate for the radial Sylvester comparison

**Scope.** This is the \(r\ge473/500=.946\) weighted facet-potential gate in the two-hinge / affine-tangent proof. It uses the companion's certified simplex-facet sample enclosures and derivative bound listed below. It does not import unproved smoothness of a particular unknown \(L\), and it does not by itself prove the variance gate or the comparison on \(r<.946\). It certifies the strict numerical margin \(\kappa_H\ge96279/40000=2.406975>2.4\).

Normalize a profile to \(\int qL(q)dq=1/6,\ \int q^2 L(q)dq=1/12\) by vertical and horizontal rescaling. Write the support as \([0,r]\) and take \(L=0\) beyond \(r\). The reference profile is \(L_\triangle(q)=1-q\) on \([0,1]\). The normalized hinge representation gives
\[
 L(ru)=r^{-2}\int F_s(u)\,d\nu(s),\qquad
 F_s(u)=\frac{\min(1-s,1-u)}{1-s^3},\quad F_1(u)=1/3
\]
with \(\nu\) a probability measure; a value at \(u=1\) does not affect the integrals. Put \(h(s)=s^3/(1+s+s^2)\), \(h=1/r-1=\int h(s)d\nu(s)\), using \(\int u^2 F_s=(1+h(s))/12\). In particular \(r\le1\), and when \(r=1\) the profile equals \(L_\triangle\) so the gate is vacuous. Let
\[
 \delta=L-L_\triangle,\qquad H=-6\int_0^1 q^3\delta(q)dq,\qquad
 K_\delta(a)=-6\int_0^1 q\,\delta(q)(q-a)_+\,dq .
\]
The goal is \(-6\int q\delta(q)\gamma(q)dq\ge \kappa_H H\).

Here \(\gamma(q)=\int_0^1\psi(qu,q(1-u),1-q,0)\,du\), with barycentric coordinates on a unit reference simplex and
\[
 \psi(\lambda)=\frac{\mathbb E|\det(\lambda,Y_1,Y_2,Y_3)|}{m_\triangle},\qquad
 m_\triangle=13/720-\pi^2/15015,
\]
where the \(Y_i\) are iid uniform barycentric four-vectors and rows are understood in the determinant. This normalized point potential is convex, hence \(\gamma\) is convex. We use \(\gamma'(0+)=-4\gamma(0)/3\) (the tetrahedral ray formula, differentiated at its vertex), \(\gamma'(1-)\le3.45\) (the companion's uniform cofactor estimate), and the certified 17 value intervals in the replay below, inclusive of the stated \(10^{-5}\) margin. The finite nonnegative measure \(\lambda=\gamma''\) on \((0,1)\) thus has mass at most \(3.45+4\gamma(0)/3<6.15\). No moment constraints on \(\gamma\) are needed in this certificate.

## 1. Allocate the affine-anchor deficit by hinge mass

Let \(\ell_0(q)=(3r-2)/r^3+(3-4r)q/r^4\) on \([0,r]\), zero beyond; this is the form with the two matched moments. Set \(\delta_0=\ell_0-L_\triangle\) and
\[
 D_s(u)=F_s(u)-(1-u)-h(s)(3u-2)
       =\frac{s^3((3-2s)-(4-3s)u)-(s-u)_+}{1-s^3}.
\]
Thus \(\delta=\delta_0+r^{-2}\int D_s(q/r)\,d\nu(s)\) with the second term zero beyond \(r\). Both parts have zero \(q\)- and \(q^2\)-moments, separately for each \(s\) in the second part. The \(H\)-values of the two parts are
\[
 H_0=(3/10)(1-r)^2=(3/10)r^2 h^2,\qquad
 H_s=(3/10)r^2 h(s)(1-s).
\]
For \(H_s\) use \(\int u^3 F_s=(1-s^5)/(20(1-s^3))\). The \(K\)-kernels divided by their respective \(H\)-values are \(A(r,q)\) and \(B(r,s,q)\) below, by elementary integration. For \(B\) take the indicated continuous limits at \(s=0,1\) although the underlying \(H_s\) there is zero. For \(A\), take the limit at \(r=1\).
\[
 A(r,q)=
 \begin{cases}
 \dfrac{10}{3}[(r+2)x^3-(r^2+2r+3)x^4/2], & x=q/r\le1,\\
 \dfrac{5}{3}\dfrac{(1-q)^3(1+q)}{(1-r)^2}, & q>r,
 \end{cases}
 \qquad B(r,s,q)=r^{-1}U(s,q/r),
\]
\[
 U(s,x)=
 \begin{cases}
 \dfrac{10}{3}\,s[(1+2s)v^3-(1+2s+3s^2)v^4/2],\quad v=x/s, & 0\le x\le s,\\
 \dfrac{5}{3}\,w v^2[6-(2+8w)v+w(1+3w)v^2],\quad w=1-s,\ v=(1-x)/w,
           & s\le x\le1,\\
 0, &x>1.
 \end{cases}
\]
In particular \(U(1,x)=10x^3(1-x)\) on \([0,1]\). One can integrate from 0 to a kernel argument below a hinge by using the two vanishing moments; above a hinge integrate from the argument to the end of the support. The formula for \(A\) above \(r\) is just \(6\int_q^1 y(1-y)(y-q)dy/H_0\). Kernel linearity gives an exact convenient combination:
\[
 K_\delta(q)=\frac3{10}r^2 \int h(s)(h+1-s)\,W(r,s,q)\,d\nu(s),
 \qquad W(r,s,q)=\frac{h A(r,q)+(1-s)B(r,s,q)}{h+1-s}.
 \tag{1}
\]
When both coefficients vanish define \(W(1,1,\cdot)=U(1,\cdot)\). The prefactors in (1) integrate to \(H\). Thus it is enough to lower bound \(\int W(r,s,q)\,d\lambda(q)\) for every \(r,s\), rather than separately demanding the same constant of \(A\) and \(B\). The latter shortcut is not valid at this cutoff. Indeed the affine anchor's \(h^2\) term protects the small \(1-s\) deficit in the rightmost hinges. Finally the zero moments and the Peano representation of \(\gamma\) give
\[
 -6\int_0^1 q\,\delta(q)\gamma(q)dq=\int_0^1 K_\delta(a)\,d\lambda(a).
\]

## 2. Absolute parameter Lipschitz bounds

For fixed \(q\in[0,1]\),
\[
 \operatorname{Lip}_r W\le19,\qquad \operatorname{Lip}_s W\le8
 \quad (r\ge .946,\ 0\le s\le1). \tag{2}
\]
We give details to control the narrow endpoint cells where direct derivative bounds on a quotient could otherwise lose uniformity.

First \(|U_x|\le10,\ |U_s|\le10/3\). On the left branch, \(3U_x/10=v^2(3P-2Qv)\) with \(P=1+2s,\ Q=1+2s+3s^2\). Its positive maximum is \(P^3/Q^2\le3\); its negative minimum is at an endpoint, at least \(-3\). Also \(3U_s/10=v^3(-a+bv)\) with \(a=2+2s\le4\) and \(b=3/2+2s+(3/2)s^2\). Its positive maximum is at an endpoint and at most 1; the magnitude at a negative interior minimum is at most \(a/4\le1\), and \(|b-a|\le1\). On the right branch, \(-3U_x/5\) is
\[
 12v-6v^2-24wv^2+4wv^3+12w^2v^3 .
\]
Its maximum over \(w\in[0,1]\) is at an endpoint in \(w\) by convexity, at most \(12v-6v^2\le6\). Its lower bound is \(v[12-6v-24(wv)+16(wv)^2]\ge v(3-6v)\ge-3\) using \(w\ge w^2\) and the minimum of the quadratic. Here \(3U_w/5=-6v^2+(4+8w)v^3-(2w+3w^2)v^4\) is nondecreasing in \(w\). At \(w=0\) it is at least \(-2\), and at \(w=1\) it is at most 1 (the deficit from 1 is \((1-v)(1+v+7v^2-5v^3)\ge0\)). The formulas match continuously at the branch boundary and extend to the endpoint cases. These estimates give the stated bounds for \(U\).

Also \(U\ge0\), \(U(s,0)=U(s,1)=0\), and \(\int_0^1 U(s,x)dx=1/2\), since for any deficit kernel \(H=2\int K\). Nonnegativity also follows directly from either branch of the formula. Its Lipschitz bound in \(x\) gives \(\sup U\le\sqrt5<9/4\) by fitting a slope-10 tent of area \((\sup U)^2/10\) under \(U\). Thus \(|\partial_r B|\le(9/4+10)/r^2<14\), \(|\partial_s B|\le10/(3r)<4\). On \(q\le r\), \(\partial_r A=(10/3)x^3[-(2+6/r)+(r+3+6/r)x]\); again its negative interior extremum is at most \((2+6/r)/4\) in magnitude before the factor \(10/3\), and at \(x=1\) the bracket is \(r+1\le2\). For \(q>r\) the derivative has magnitude at most \(20/3\). Hence \(|\partial_r A|\le7\).

The delicate mixture-weight derivative is harmless: for \(q\le r\),
\[
 A(r,q)-B(r,1,q)
 =\frac{10(1-r)}{3r}x^3[-(r+3)+(r^2+3r+6)x/2],
\]
whose bracket times \(x^3\) has absolute value at most 1 by the same extremum test. For \(q>r\), \(B(r,1,q)=0\) and \(A(r,q)\le (5/3)(1-r)(1+r)\). Thus \(|A-B(r,1)|\le(10/3)h\), and \(|A-B(r,s)|\le4(h+1-s)\). Differentiate \(W=\eta A+(1-\eta)B\) with \(\eta=h/(h+1-s)\). The terms differentiating \(\eta\) contribute at most \(4/r^2\) and 4 in \(r,s\), respectively. Add the previous bounds and extend continuously at \((1,1)\) to get (2). All partial derivative arguments are inside the indicated formula branches; continuity and integrating a one-sided bound bridge the finitely many branch changes.

## 3. Exact grid certificate, no numerical convex optimization

Take the finite center net \(r=i/1000\) for \(946\le i\le1000\), \(s=j/1000\) for \(0\le j\le1000\). At each center let \(P W\) be the linear interpolant of \(q\mapsto W(r,s,q)\) on the 17 points \(q_k=k/16\). Since \(W(r,s,0)=W(r,s,1)=0\), the integral of the interpolant against \(\lambda\) is the corresponding linear combination of the discrete second differences of \(\gamma\), divided by the mesh step \(1/16\). This follows by testing each usual hat function against \(\gamma''\), or by piecewise integration by parts. The exact lower bound on this combination is obtained by taking the lower or upper sample endpoint at each coefficient according to its sign.

On a mesh interval \(I=[l,u]\) of length \(d\), the secant difference \(P W-W\) is the integral of a nonnegative Green kernel of \(I\) times \(W''\). The kernel is pointwise bounded by \(d/4,q-l,u-q\) at its integration coordinate \(q\), and its integral over the full interval is at most \(d^2/8\). Therefore its integral over any subinterval \([a,b]\subset I\) is at most
\[
 \min\{d^2/8,\ (b-a)d/4,\ (b-a)((a+b)/2-l),\ (b-a)(u-(a+b)/2)\}.
\]
Split into the polynomial branches of \(A,B\). Both functions have continuous first derivatives on the open \(q\)-range when the corresponding weights in \(W\) are nonzero. This follows for \(A\) by matching at \(q=r\), for the internal \(B\) hinge from its integral formula, and at its support endpoint \(q=r\) from quadratic vanishing for \(s<1\). Thus there is no derivative-jump correction. On each branch take the maximum of the positive second derivative (a concave or convex quadratic in the local coordinate) and multiply by the above integral bound. Combining these gives an upper error \(E_I\) for \(P W-W\) on \(I\). By convexity the \(\lambda\)-mass on \(I\) is bounded by the difference of the outer two secant slopes from the adjacent intervals, using the given one-sided endpoint derivatives when needed. The replay uses the outward-rounded sample endpoints in these mass bounds. Subtract the sum of \(E_I\) times these mass bounds.

The exact replay gives at least \(249/100\) at every center (the least certified value is about 2.4938450638 at \(r=473/500,s=33/1000\)). For any off-grid \(r,s\), use a nearest center (both errors at most \(1/2000\)), (2), and \(\lambda((0,1))<6.15\). Thus
\[
 \int W\,d\lambda
 \ \ge\ 249/100-\frac{(19+8)\,6.15}{2000}
 =2.406975.
\]
Together with (1) this proves the required quadratic-deficit bound.

## 4. Replay (Python 3 standard library)

All decisions and assertions are exact fractions. Printing approximate minima is optional and is not used for a decision. The sample input intervals match the companion certificate; the padded decimals are exact rationals in the code.

```python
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
```

## 5. Independent shorter quadratic remainder bound on the same tail

With the same notation and \(r\ge.946\), one has
\[
 P\,\frac{6\int q\delta(q)^2\,dq}{H}\le 11/5,\qquad P=69/40=3.45/2, \tag{3}
\]
unless \(H=0\), in which case the profile is the tetrahedral one. Together with the Peano certificate this implies the strict tangent comparison on the entire non-tetrahedral tail. In fact at fixed \(q\) one integrates \(\Gamma(q,t-(1-q)/2)\) between \(t=1-q\) and \(t=L(q)\); its \(3.45\)-Lipschitz bound in \(t\) bounds the difference by \(\delta(q)\gamma(q)+P\delta(q)^2\) for either sign of \(\delta\). Thus the signed volume integral of the normalized one-point potential relative to the tetrahedron is at most \(-\kappa_H H+P\,6\int q\delta^2<0\).

For (3), take the Hilbert norm \(\|f\|^2=6\int qf^2\), and set \(D_s^r=D_s(q/r)/r^2\) on \([0,r]\) and zero elsewhere. The affine anchor \(\delta_0\) is affine on \([0,r]\); the two matched moments give \(\langle\delta_0,D_s^r\rangle=0\). For \(h>0\) use the positive weight \(\chi(s)=3/5+2h(s)/(5h)\), of \(\nu\)-mean one. Weighted Hilbert Jensen gives
\[
 \|\delta\|^2
 \le \|\delta_0\|^2+\int\|D_s^r\|^2/\chi(s)\,d\nu(s).
\]
Direct polynomial integration gives the following normalized norm ratios (continuous extensions for zero \(H_s\)):
\[
 R_0=\|\delta_0\|^2/H_0=\frac{5(1-r)(r+3)}{3r^4},
 \qquad
 R_s=\|D_s^r\|^2/H_s=\frac{5s(3s+1)}{3r^4(1+s+s^2)}.
\]
For \(R_s\), use \(D_s=F_s-A_s\) with \(A_s=(1-u)+h(s)(3u-2)\) the weighted affine projection, and
\[
 \int u F_s(u)^2du=\frac{1/12-s^3/3+s^4/4}{(1-s^3)^2},
 \qquad \int u A_s(u)^2du=1/12-h(s)/6+h(s)^2/4.
\]
For \(R_0\), integrating the affine \(\delta_0\) on \([0,r]\) and \(-(1-q)\) on \([r,1]\) gives \(\|\delta_0\|^2=(1-r)^3(r+3)/(2r^4)\). Allocating the anchor by \(h(s)\) as in (1), the left side of (3) is bounded by the supremum of
\[
 P\,\frac{hR_0+tR_s/\chi(s)}{h+t},\qquad t=1-s. \tag{4}
\]

Write \(h=(1-r)/r\le h_*=27/473\) and \(k=(2/5)h(s)\). The anchor term \(hR_0/(h+t)\) is nondecreasing in \(h\) (use \(r=1/(1+h)\)). The second term has dependence proportional to \(t(1+h)^4h/[(h+t)((3/5)h+k)]\). For \(s\le3/4\), the logarithmic derivative is nonnegative because \(4/(1+h)\ge1/(h+t)\), while the other logarithmic terms \(1/h-(3/5)/((3/5)h+k)\) are nonnegative. For \(3/4\le s\le97/100\), the latter terms minus \(1/(h+t)\) are nonnegative since \(kt\ge81/37000>(3/5)h_*^2\). Thus on \(s\le97/100\) it suffices to check (4) at \(r_*=473/500\). For \(s\ge97/100\) use \(R_s\le 20/(9r_*^4)\), \(h/(h+t)\le1\), and \(k\ge(2/5)h(97/100)\); this bounds (4) by
\[
 P\left[R_0(r_*)+\frac{20}{9r_*^4}\frac{3/100}{(2/5)h(97/100)}\right]
 =\frac{87250143056531250}{45683541672033793}< 11/5.
\]

At \(r_*\), multiplying (4) by positive denominators reduces the bound \(11/5\) to nonnegativity of the quartic
\[
 \left(\frac{11}{5}(h_*+1-s)-P h_*R_0(r_*)\right)
  [3h_*(1+s+s^2)+2s^3]
  -\frac{25P h_*}{3r_*^4}(1-s)s(3s+1).
\]
In each of the eight intervals \([j/8,(j+1)/8]\), its five degree-four Bernstein coefficients are positive: the minimum over the 40 coefficients is \(38647105079278233/14334310712895345920\). This is a standalone finite rational check: expand the displayed quartic as \(\sum A_k s^k\), and in interval \(j\) use the degree-four coefficient of index \(v\)
\[
 \sum_{i=0}^v \frac{\binom vi}{\binom4i\,8^i}
             \sum_{k=i}^4 A_k\binom ki (j/8)^{k-i}.
\]
It proves (3). The weighted Jensen step is essential to this simple bound; unweighted Jensen loses much more near high-\(s\) hinges.

**Endpoint derivative used in the sample mass bound.** For a vertex \(v\) of \(\Delta\) and fixed \(Z\) on the opposite facet, write \(X_i=v+\rho_i(Y_i-v)\) with independent \(\rho_i\) of density \(3\rho^2\) and \(Y_i\) uniform on that facet, independent from the radii. For almost every facet triple write \(Z=\sum b_iY_i\), \(\sum b_i=1\). On moving \(v\) to \(v+\tau(Z-v)\), its determinant with the three \(X_i\) is the determinant at \(v\) multiplied by \(1-\tau\sum_i b_i/\rho_i\), by the rank-one determinant formula. Its absolute derivative at \(\tau=0\) is thus the original absolute determinant times \(-\sum b_i/\rho_i\). Differentiation under the expectation is justified: after extracting \(\prod\rho_i\), each \(b_i\) times the facet determinant is a bounded signed facet minor, and \((\prod\rho_j)/\rho_i\le1\). Under the resulting product tilt \(\prod\rho_i\), the mean of \(1/\rho_i\) is \(4/3\), independently of the facet triple. This derivative is \(-4\psi(v)/3\) for each fixed \(Z\). In the definition of \(\gamma(q)\), the point at \(q=0\) is \(v\) and the \(q\)-path goes to the edge of the opposite facet with the angular parameter fixed. Integrating gives \(\gamma'(0+)=-4\gamma(0)/3\).
