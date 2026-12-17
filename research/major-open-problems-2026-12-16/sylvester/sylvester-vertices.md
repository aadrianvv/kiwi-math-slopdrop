# Strict monotonicity of the expected vertex count in dimensions at least four

Research draft, 17 December 2026; independently proof-checked; literature priority remains provisional.

**Theorem.** Let $K$ be any full-dimensional compact convex body in $\mathbb R^d$, $d\ge4$, and let $X_i$ be independent and uniformly distributed on $K$. Write $P_n=\operatorname{conv}\{X_1,\ldots,X_n\}$ and $f_0$ for the number of vertices. For each integer $n\ge d+1$,
\[
 E f_0(P_{n+1})-E f_0(P_n)>
 \sum_{k=2}^d 2^{k-n}\binom{n-k-1}{d-k}>0. \tag{1}
\]
For $1\le n\le d$ the difference is 1 by general position. No smoothness, curvature or symmetry hypothesis on $K$ is made. This is an assertion about **vertices**, not all face numbers in higher dimension.

**Source and scope.** [Van H. Vu, *Sharp concentration of random polytopes* (2005), §8.1](https://doi.org/10.1007/s00039-005-0541-8) asked whether the expected vertex count is nondecreasing. [Devillers, Glisse, Goaoc, Moroz and Reitzner](https://arxiv.org/abs/1211.7020) proved the planar case, and Aiger proved the three-dimensional case in December 2026. The proof here extends D. Aiger, [Monotonicity of Expected Face Numbers of Random Polytopes in $\mathbb R^3$](https://arxiv.org/pdf/2612.05819), especially §§4–6. His three-dimensional folding, radial reduction, matched-quantile slice coupling, cap estimates and rational subsolution are the starting point throughout. Here we give a dimension-independent derivation of the volume formula, extend the coupling to $(d-2)$-dimensional fibers, track the constants and close the final scalar test in all $d\ge4$. The expression on the right of (1) reduces in $d=3$ to Aiger's $(n-1)/2^{n-2}$. Neither this argument nor its source compares mean simplex volumes across different $K$.

## 1. The cap-body volume formula

Translate and dilate so $|K|=1$ and its centroid is $0$. For $0<w<1$ and a unit vector $u$, let $t(u,w)$ cut off the upper $w$ fraction by $u\cdot x\ge t(u,w)$, and let $b(u,w)$ be the centroid of that cap. Define
\[
 C_w=\left\{\frac1w\int_K f(x)x\,dx:0\le f\le1,\ \int_K f(x)\,dx=w\right\},
 \quad h_w=h_{C_w},\quad v(w)=|C_w|,\quad q_0(w)=w^d v(w).
\]
The set is compact convex by weak-star compactness, contained in $K$, and its unique supporting point in direction $u$ is $b(u,w)$: subtract the constant threshold times the prescribed mass to see that only the upper cap maximizes, up to null sets. Every nonzero projection has strictly positive upper-fraction mean, so $0$ is interior to $C_w$. Also $C_w\subset\operatorname{int}K$ since support inequalities are strict in all directions. Quantiles are jointly continuous in $(u,w)$ including the limiting support endpoints: projection distributions are continuous, strictly increasing in their support interiors, and supports vary continuously. Cap centroids are jointly continuous for $0<w<1$ by dominated convergence. The integrated quantile formula gives
\[
 \partial_w(w h_w(u))=t(u,w),\qquad q_0(1-w)=q_0(w), \tag{2}
\]
where symmetry follows by replacing $f$ by $1-f$. The support derivative is uniform in $u$ at each interior $w$.

We first verify
\[
 M_n:=E|P_n|=A_n\int_0^1(1-w)^{n-d-1} q_0(w)\,dw,\qquad
 A_n=(n-d)\binom nd,\qquad n\ge d+1. \tag{3}
\]
Here is a proof by mixed-volume induction, included to make the argument independent of a higher-dimensional empirical approximation. Write $Z_p=(1-p)C_{1-p}$, with endpoint slices $\{0\}$, and let $F_u,Q_u$ be the projection distribution and quantile, respectively. Thus $h_{Z_p}(u)=\int_p^1 Q_u(s)\,ds$. For any $j=0,\ldots,d$ and list $B$ of $d-j$ fixed compact convex bodies, using the convention $V(L[d])=|L|$ for mixed volumes, we claim
\[
 E V(B,P_n[j])=(n-j)\binom nj\int_0^1 p^{n-j-1}V(B,Z_p[j])\,dp
 \quad(n>j). \tag{4}
\]
The case $j=0$ is immediate. In the induction step take the fixed factors to be polytopes first. Use the ordinary mixed area measure $S$ normalized by $dV(L_1,\ldots,L_{d-1},D)=\int h_D\,dS(L_1,\ldots,L_{d-1})$. On polytopes the mass at a normal is the $(d-1)$-dimensional mixed volume of the exposed faces translated into the perpendicular subspace, by polarization of the facet area formula. Define a finite positive measure $\mu_j$ on sphere times $[0,1]$ by
\[
 \int\phi\,d\mu_j
 =E\int\phi(u,F_u(u\cdot X_1))\,dS(B,P_j[j-1];u).
\]
All $j$ samples tie at contributing normals: otherwise the face of $P_j$ has dimension less than its multiplicity $j-1$, giving zero mixed volume. In fact for $n\ge j$,
\[
 E\int\phi(u,F_u(h_{P_n}(u)))\,dS(B,P_n[j-1];u)
 =\binom nj\int \phi(u,p)p^{n-j}\,d\mu_j. \tag{5}
\]
To verify the tie count, fix faces of the polytopes in $B$ and let $W$ span their direction spaces (zero for an empty list). If $\dim W<d-j$ their mixed face contribution vanishes by dimension. Otherwise, any $j$ differences from $j+1$ distinct samples to their common first sample span the quotient by $W$ almost surely, by absolute continuity and the nonzero minors criterion; there are only finitely many choices. So no nonzero normal perpendicular to $W$ ties $j+1$ samples. Exactly $j$ therefore tie at every contributing normal. For any specified $j$ samples the mixed area masses with their hull are unchanged when the others all lie strictly below the tied level; extra ties are null conditionally at each of finitely many normals. Their conditional probability of lying below is $p^{n-j}$. This proves (5) including $j=1$, when there is just one winner at each fixed normal.

Test (5) against $h_L(u)$ for an arbitrary final body $L$. By induction (4) at $j-1$ and $(n-j+1)\binom n{j-1}=j\binom nj$, comparison for every $n\ge j$ gives
\[
 d\mu_j(u,p)=j\,dS(B,Z_p[j-1];u)\,dp. \tag{6}
\]
Indeed signed spans of support functions approximate every continuous spherical function: add a sufficiently large constant to any smooth function to make its homogeneous extension convex (its spherical Hessian plus value times identity becomes positive, and opposite values have positive sum), and subtract the ball support. Products with polynomials in $p$ are dense by Stone–Weierstrass. The measures are finite by common boundedness and by testing area masses against the unit ball.

For $G(p)=V(B,Z_p[j])$ one has $G'(p)=-(j/d)\int Q_u(p)\,dS(B,Z_p[j-1];u)$ by telescoping the difference quotient over one copy at a time, using the uniform support derivative and weak continuity of mixed area measures. Taking $\phi(u,p)=Q_u(p)$ in (5) and using (6) therefore gives $E V(B,P_n[j])=-\binom nj\int_0^1p^{n-j}G'(p)\,dp$. Integration by parts, with $G(1)=0$, proves (4); bounded Hausdorff approximation removes the fixed-polytope restriction. Now $j=d$ gives (3).

## 2. Folding the expected-vertex difference

Set $M_d=0$. Exchangeability and conditioning on all points but one give Efron's identity $Ef_0(P_{n+1})=(n+1)(1-M_n)$, since boundary ties are null. We prove that (1) follows from
\[
 Q(w):=v(w)-w v'(w)<1\qquad(0<w\le1/2). \tag{7}
\]
The derivative exists continuously at interior $w$ by (2) and the same mixed-volume differentiation as above. Symmetry of $q_0$ gives $Q(1/2)=(d+1)v(1/2)$.

Write $a=n-d-1\ge0$, and define
\[
 \kappa(w)=w^d(1-w)^a+w^{n-1}-\frac an w^{n-2},\qquad G(w)=w^2\kappa(w).
\]
This is strictly positive on $0<w\le1/2$: for $a=0$ it is $2w^d$, otherwise rewrite it as $w^d(1-w)((1-w)^{a-1}-w^{a-1})+(d+1)w^{n-2}/n$. From (3), folding about $1/2$ and using $n A_{n-1}=a A_n$ (taking $A_d=0$), one obtains
\[
 (n+1)M_n-nM_{n-1}=A_n\int_0^{1/2} G'(w)\frac{v(w)}w\,dw ,
\]
since $G'=w^{d+1}[(n+1)((1-w)^a+w^a)-a((1-w)^{a-1}+w^{a-1})]$ with the last term omitted for $a=0$. Integrate by parts using $(v/w)'=-Q/w^2$ and $G(1/2)=(d+1)/(n2^n)$. The lower endpoint term vanishes since $v\le1$. Thus under (7),
\[
 (n+1)M_n-nM_{n-1}
 =A_n\left[\frac{Q(1/2)}{n2^{n-1}}+\int_0^{1/2}\kappa(w)Q(w)\,dw\right]
 <A_n\left[\frac{1}{n2^{n-1}}+\int_0^{1/2}\kappa(w)\,dw\right].
\]
One may first integrate from $\epsilon>0$; the limits exist by the bounded left integrand near zero and the vanishing lower endpoint term. Now $1/A_n=\int_0^1w^d(1-w)^a\,dw$, and direct integration of powers gives
\[
 \frac1{A_n}-\frac1{n2^{n-1}}-\int_0^{1/2}\kappa(w)dw
 =\int_0^{1/2} w^a\left[(1-w)^d-w^d-d(1-2w)w^{d-1}\right]dw.
\]
Expand $(1-w)^d=(w+(1-2w))^d$. For $k\ge2$ the corresponding term times $A_n$ is
$A_n\binom dk\,2^{k-n}\mathrm{B}(n-k,k+1)=2^{k-n}\binom{n-k-1}{d-k}$. This proves the reduction to (7).

## 3. Reduction to a cap and two linear functionals

Fix $w\le1/2$, $w>0$, and $u$ a unit vector. Write $h=h_w(u)>0$, $t=t(u,w)$, $b=b(u,w)$, and let $\lambda>1$ be determined by $z_*=\lambda b\in\partial K$. We shall prove
\[
 \lambda^d h>(d+1)h-dt. \tag{8}
\]
Indeed with $S_{C_w}$ the ordinary surface area measure,
\[
 Q(w)=\frac1d\int ((d+1)h_w(u)-dt(u,w))\,dS_{C_w}(u),
 \quad
 1=\frac1d\int \lambda(u)^d h_w(u)\,dS_{C_w}(u).
\]
The first formula is (2) and first variation of volume. For the second, the cone-volume element at a regular boundary point $x$ of $C_w$ is $(x\cdot\nu_x)d\mathcal H^{d-1}(x)/d$; stretching each ray to $K$ multiplies it by $\lambda^d$. This follows from radial integration, or the area formula for $(x,s)\mapsto sx$ on the Lipschitz boundary times $0\le s\le\lambda(x)$. Irregular points have boundary measure zero, and the unique support point for the resulting normal is $b(u,w)$. Thus (8) implies (7).

Translate and reflect to $K_c=z_*-K$, with centroid $z_*$. Choose any supporting outward normal $\nu$ of $K$ at $z_*$ and put
\[
 U(y)=\frac{u\cdot y}{\lambda h},\quad
 V(y)=\frac{\nu\cdot y}{\nu\cdot z_*},\quad
 x=\lambda^{-1},\quad \delta=1-x,\quad
 \tau=1-\frac{t}{\lambda h},\quad \eta=\tau-\delta.
\]
Both linear functionals have mean 1 on $K_c$, and $V\ge0$ there. The reflected cap is $\{U\le\tau\}$ of volume $w$, centroid $\delta z_*$, with both means $\delta$; hence $\eta>0$. The bulk $\{U>\tau\}$ has both means $\gamma=(1-w\delta)/(1-w)=\delta+x/(1-w)>\tau$. Inequality (8) is equivalent to
\[
 \eta<\frac{1-x^d}{d x^{d-1}}. \tag{9}
\]

## 4. Coupling the slices in dimension $d$

Let $[l,r]$ be the range of $U$ on $K_c$. Denote the density of $U$ by $f(s)^{d-1}$, the conditional mean of $V$ on the slice by $m(s)$ and the slice moment by $M(s)=f(s)^{d-1}m(s)$. On $l<s<r$, the slices have positive $(d-1)$-volume, $f>0$ is concave by Brunn–Minkowski, and $M$ is nonnegative and continuous. For continuity, use convergence of the indicators of the slices off their relative boundaries (a relative-interior point of a transverse slice is interior to the body) and bounded convergence. In particular
\[
 \int_l^\tau f^{d-1}=w,\quad \int_l^r f^{d-1}=1,\quad
 \int_l^\tau M=\int_l^\tau s f^{d-1}\,ds=w\delta,\qquad
 \int_l^r M=\int_l^r s f^{d-1}\,ds=1 .
\]

For interior $s_0,s_1$ and $s_\lambda=(1-\lambda)s_0+\lambda s_1$, $0<\lambda<1$, we claim
\[
 M(s_\lambda)\ge
 \big((1-\lambda)f(s_0)+\lambda f(s_1)\big)^{d-1}
 \big((1-\lambda)m(s_0)+\lambda m(s_1)\big). \tag{10}
\]
Choose coordinates $(s,a,z)$ with $s=U$, $z\in\mathbb R^{d-2}$, $V=c_0s+c_1 a$, and constant positive volume Jacobian $J$ (if $U,V$ are proportional take any second coordinate). Let $\ell_s(a)$ be $J$ times the $(d-2)$-volume of the corresponding fiber. It is positive and continuous in the interior of the $a$-range of the slice, by Brunn–Minkowski. Write $a_i(p)$ for the quantile in $a$ under the density $\ell_{s_i}/f(s_i)^{d-1}$ and $L_i=\ell_{s_i}(a_i(p))$. Then $a_i'(p)=f(s_i)^{d-1}/L_i$ on $(0,1)$. Use $a_\lambda(p)=(1-\lambda)a_0(p)+\lambda a_1(p)$, with the same quantile $p$. With weights $\omega=(1-\lambda,\lambda)$ we have, by convexity of $K_c$, Brunn–Minkowski in $d-2$ dimensions and Hölder,
\[
 \ell_{s_\lambda}(a_\lambda(p))a_\lambda'(p)
 \ge\left(\sum_{i=0}^1\omega_i L_i^{1/(d-2)}\right)^{d-2}
       \left(\sum_{i=0}^1\omega_i\frac{f(s_i)^{d-1}}{L_i}\right)
 \ge \left(\sum_{i=0}^1\omega_i f(s_i)\right)^{d-1}.
\]
Multiply by $c_0s_\lambda+c_1a_\lambda(p)=\sum_i\omega_i(c_0s_i+c_1a_i(p))\ge0$. The map $p\mapsto a_\lambda(p)$ is strictly increasing into the interpolated slice's range. Integrating on compact subintervals and exhausting $(0,1)$ proves (10) since the omitted part of the slice has nonnegative moment.

## 5. Scalar cone estimates

Use the notation
\[
 W(s)=\int_l^s f^{d-1},\quad I(s)=\int_l^s W,\quad
 \theta(s)=I(s)/W(s),\quad F=\sup_{l<s\le\tau} f(s),
 \quad q=(1-w)^{1/d},\quad a=w^{1/d}.
\]
Here $F$ is finite and positive, and $\theta(\tau)=\eta$ by integration by parts. Both $g=W^{1/d}$ and $b_0=(1-W)^{1/d}$ are concave by Brunn–Minkowski on the clipped bodies; they are continuously differentiable in the interior. We need
\[
 \frac1{1-w}\int_\tau^r f^d\ge \frac d{d+1}qF,
 \qquad
 \theta'(s)\ge \frac1{d+1},
 \qquad
 \frac x\eta\ge\frac{d(1-a)}a. \tag{11}
\]
For $s\le\tau\le \xi$ in the interior, $-b_0'(\xi)\ge-b_0'(s)=f(s)^{d-1}/(d b_0(s)^{d-1})\ge f(s)^{d-1}/d$. Thus $f(\xi)\ge F b_0(\xi)$. Integrating against $f^{d-1}=-d b_0^{d-1} b_0'$ proves the first inequality.

The tangent to $g$ at $s$ dominates $g$ to its left and vanishes at a point no greater than $l$. Integrating its $d$-th power from that zero gives
\[
 I(s)\le \frac{g(s)^{d+1}}{(d+1)g'(s)}
       =\frac{d W(s)^2}{(d+1)f(s)^{d-1}} .
\]
Then $\theta'=1-I f^{d-1}/W^2\ge1/(d+1)$. The tangent at $\tau$ reaches 1 no later than $r$; integrate one minus its $d$-th power up to that point to find
\[
 (1-w)(\gamma-\tau)=\int_\tau^r(1-W)
 \ge \frac{d-(d+1)a+a^{d+1}}{(d+1)g'(\tau)}.
\]
Since $I(\tau)=w\eta$, the preceding upper bound gives $1/((d+1)g'(\tau))\ge\eta/a$. Substitute into $x=(1-w)\eta+(1-w)(\gamma-\tau)$ to obtain the last part of (11).

## 6. Cumulative moment subsolution

Put $N(s)=\int_l^s M$. We prove
\[
 \frac\gamma\delta-\frac{\gamma-\tau}{\eta}
 < c,\qquad c=d+1-\frac{d(d-1)}{d+2}q . \tag{12}
\]
For fixed $l<b<s\le\tau<y<r$, apply (10) with $(s_0,s_1)=(\xi,y)$ for $b\le\xi\le s$. Subtract $M(\xi)$, divide by $\lambda$, and integrate. The right side tends as $\lambda\downarrow0$ to
\[
 \int_b^s\left[\left((d-1)\frac{f(y)}{f(\xi)}-d\right) M(\xi)
                   +f(\xi)^{d-1}m(y)\right]d\xi
\]
by a polynomial expansion uniform on the fixed compact interval. On the left changing variables to $(1-\lambda)\xi+\lambda y$ gives the limit $\int_b^s M+(y-s)M(s)-(y-b)M(b)$ by continuity. Drop the nonpositive boundary term, use $f(\xi)\le F$ and $M\ge0$, then let $b\downarrow l$ to get
\[
 (y-s)M(s)+\left(d+1-(d-1)\frac{f(y)}F\right)N(s)
 \ge m(y)W(s).
\]
Average in $y$ on the bulk with density $f(y)^{d-1}/(1-w)$. Both $y$ and $m(y)$ have mean $\gamma$ there. The first bound in (11) gives
\[
 Y N'+\alpha N\ge\gamma W,\qquad
 Y=\gamma-s>0,\qquad \alpha=d+1-\frac{d(d-1)}{d+1}q.
\]
Consider $\widetilde N=\gamma I/D$, $D=Y+c\theta$. We have $1+\alpha-c=c/(d+1)$ and $\alpha-c<0$. Direct differentiation gives
\[
 \frac{D^2}{\gamma}(Y\widetilde N'+\alpha\widetilde N-\gamma W)
 =I\big[(1+\alpha-c-c\theta')Y+c(\alpha-c)\theta\big]<0
\]
by (11). Thus $Y^{-\alpha}(N-\widetilde N)$ is strictly increasing, and tends to zero at $l$ since $D\ge\gamma-\tau>0$. Evaluating at $\tau$ gives $w\delta>\gamma w\eta/(\gamma-\tau+c\eta)$, exactly (12).

## 7. The dimension-dependent comparison

Suppose (9) fails. Combining $\eta/x\ge(1-x^d)/(d x^d)$ with (11) implies
\[
 1-x^d\le a=w^{1/d}\le 2^{-1/d},
 \qquad x\ge(1-2^{-1/d})^{1/d}. \tag{13}
\]
Since $\gamma=\delta+x/(1-w)$ and $\gamma-\tau=x/(1-w)-\eta$, (12) would imply
\[
 \psi_d(x):=\frac{x}{1-x}-\frac{d x^d}{1-x^d}
 \le x\left(\frac1\delta-\frac1\eta\right)
 <(d-1)q^d\left(1-\frac{dq}{d+2}\right). \tag{14}
\]
The last expression increases in $q\in[0,1]$, so it is at most $2(d-1)/(d+2)$. Also
\[
 \psi_d(x)=\frac{\sum_{k=0}^{d-1} kx^k}{\sum_{k=0}^{d-1} x^k}
\]
is increasing in both $x\in(0,1)$ and $d$: the derivative in $\log x$ is a positive variance, and increasing $d$ adds the largest value. Here are elementary rational checks contradicting (14).

* $d=4$: if $x\ge2/3$, then $\psi_4(x)\ge66/65>1$. Otherwise (13) gives $x>3/5$ (since $(1-(3/5)^4)^4>1/2$), and $w\ge(1-x^4)^4>(1-(2/3)^4)^4>2/5$. Thus $q^4<3/5$ and $q\ge2^{-1/4}>4/5$, so the right side of (14) is less than $3(3/5)(1-8/15)=21/25$, whereas $\psi_4(x)>\psi_4(3/5)=123/136>21/25$.
* $d=5$: $(1-(33/50)^5)^5>1/2$ gives $x>33/50$, and $\psi_5(33/50)=19704234/16080271>8/7$.
* $d\ge6$: put $t_0=69/100$. Since $(1-t_0^6)^6>1/2$, we have $6 t_0^6<6(1-2^{-1/6})$. The function $d(1-2^{-1/d})$ increases by $e^s>1+s$ for $s>0$, whereas $d t_0^d$ decreases for integers $d\ge6$. Thus (13) gives $x>t_0$ throughout. For $6\le d\le9$, $\psi_6(t_0)>16/11$; for $d=10$, $\psi_7(t_0)>3/2$; and for $d\ge11$, $\psi_{11}(t_0)>2$. Each comparison follows by direct integer substitution into the finite-sum formula for $\psi$.

This excludes failure of (9), proving (8), (7), and finally (1).
