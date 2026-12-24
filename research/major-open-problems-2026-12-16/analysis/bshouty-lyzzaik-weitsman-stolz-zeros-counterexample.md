# A differentiable harmonic-disk boundary value with infinitely many radial dilatation zeros

Independent review requested.

**Original problem.** Problem 3.19 in D. Bshouty and A. Lyzzaik, *Problems and Conjectures in Planar Harmonic Mappings*, J. Analysis 18 (2010), 69–81, printed p. 76 (https://www.researchgate.net/publication/250916651_Problems_and_conjectures_in_planar_harmonic_mappings; author's supplied text), attributes the question to A. Lyzzaik, D. Bshouty and A. Weitsman. If the circular boundary function of the generalized Riemann map $\mathbb D\to\mathbb D$ for a Blaschke-product dilatation has a finite derivative at a point, must the dilatation have only finitely many zeros in each Stolz angle there? Their later joint paper *On the boundary behavior of univalent harmonic mappings*, Ann. Acad. Sci. Fenn. Math. 37 (2012), 135–147, Theorems 1–2 and the final question of §3, proves this when the derivative is zero or sufficiently small and asks about other values (https://www.acadsci.fi/mathematica/Vol37/vol37pp135-147.pdf#page=6). Searches under both formulations and citations did not locate an exact answer. The construction below provides a disk-to-disk counterexample, with infinitely many zeros on the radius itself. It does not contradict the small-derivative theorem.

**Theorem.** There is a sense-preserving harmonic homeomorphism $f:\mathbb D\to\mathbb D$ which extends continuously to $\overline{\mathbb D}$, satisfies $f(0)=0$ and $f_z(0)>0$, and has the following properties. Its boundary function is differentiable at $1$ (with a finite nonzero derivative in the angular coordinate), its analytic dilatation is a pure infinite Blaschke product up to a unimodular constant, and the dilatation has infinitely many zeros in $(0,1)$ accumulating at $1$.

## 1. Build the boundary argument

For the moment do not normalize the value at the origin. Fix $1/2<\gamma<1$, and let $C_\gamma$ be the Cantor distribution function on $[0,1]$ of the two-interval self-similar construction with contraction factor $l=2^{-1/\gamma}<1/2$ and weights $1/2,1/2$. It is continuous, nondecreasing, $\gamma$-Hölder and constant on the complementary intervals; its measure $\mu_\gamma$ has
\[
 \mu_\gamma([x-d,x+d])\ge c_\gamma d^\gamma\qquad
 (x\in\operatorname{supp}\mu_\gamma,\ 0<d\le1).
 \tag{1}
\]
For clarity, choose the generation with $l^k\le d<l^{k-1}$. The generation-$k$ interval containing $x$ lies inside this neighborhood and has mass $2^{-k}=l^{\gamma k}\ge l^\gamma d^\gamma$. Conversely, the gaps between neighboring generation-$k$ intervals are at least $(1-2l)l^{k-1}$, so an interval of radius $d$ meets only $O_\gamma(1)$ generation-$k$ intervals, proving the upper mass bound and Hölder continuity. Endpoints of the Cantor support cause no problem in either bound.

On $[0,\pi]$ choose a smooth nonnegative bump $q$ supported in $(1,2)$ and positive on a closed subinterval there. Choose a nonnegative nonzero smooth bump $U$ supported in $(1,2)$, now in the original, unscaled angular variable. Fix $a_0>0$ with $a_0\|U'\|_\infty<1/4$, and let the real parameter $a$ range over $[-a_0,a_0]$. Take $\epsilon_j=\epsilon_*/(j+1)$ with $\epsilon_*\|q'\|_\infty<1/4$, and $\delta_j=2^{-2^{j+J}}$ with $J$ large. Set
\[
 \chi_a^{\rm base}(t)
 =t+aU(t)+\sum_{j\ge1}(-1)^j\epsilon_j\delta_j q(t/\delta_j)
 \quad(0\le t\le\pi).
 \tag{2}
\]
All small-scale bands are disjoint and far from $\operatorname{supp}U$. The function is continuous on the closed interval, goes from $0$ to $\pi$, has derivative between $1/2$ and $3/2$ on $(0,\pi)$, and $\chi_a^{\rm base}(t)/t\to1$ as $t\downarrow0$ uniformly in $a$.

Take a fixed partition of $(0,\pi]$ locally finite away from $0$, with interval lengths $O(t^2)$ near $t=0$ (for example consecutive reciprocal-integer intervals there, subdivided further if desired). On each cell $[u,v]$ replace $\chi_a^{\rm base}$ by
\[
 \chi_a(t)=\chi_a^{\rm base}(u)
 +[\chi_a^{\rm base}(v)-\chi_a^{\rm base}(u)]
      C_\gamma((t-u)/(v-u)).
 \tag{3}
\]
Set $\chi_a(0)=0$ and extend oddly to $[-\pi,\pi]$. This is continuous and nondecreasing, with total increment $2\pi$. In a neighborhood of zero,
\[
 |\chi_a(t)-\chi_a^{\rm base}(t)|\le C t^2,\qquad
 |\chi_a(t)|\le C|t|,\qquad
 \lim_{t\to0}\chi_a(t)/t=1,
 \tag{4}
\]
uniformly in $a$. The mesh can also be made arbitrarily fine off any neighborhood of zero, preserving (4).

Tune the parameter to ensure
\[
 \beta(\chi_a):=\frac1{2\pi}\int_{-\pi}^{\pi}
       \frac{1-\cos\chi_a(t)}{1-\cos t}\,dt=1.
 \tag{5}
\]
Here and below integrals at $t=0$ are read as improper or Lebesgue integrals; the integrand in (5) is bounded near zero by (4). To see the tuning, first omit the small-scale bumps and the Cantor interpolation. The family $t+aU(t)$ gives $\beta=1$ at $a=0$, strictly less at $a=-a_0$ and strictly more at $a=a_0$ because $U\ge0$ and $1-\cos s$ is strictly increasing for $0<s<\pi$. Preserve those strict margins by taking $J$ large and then the mesh fine. Indeed the integrands for all families are uniformly bounded on any sufficiently small interval about $0$, making its absolute contribution as small as desired; outside that interval the small-scale bumps are absent for sufficiently large $J$, and Cantor interpolation converges uniformly to the base functions as the mesh is refined. Finally $\beta(\chi_a)$ is continuous in $a$ by dominated convergence, so (5) holds for at least one $a$. Fix it and write $\chi$ for (3).

Let $f=P[e^{i\chi}]$ be the Poisson integral on the disk. The boundary map is continuous, weakly monotone, onto the circle, and of degree one. The weak-monotone form of Radó–Kneser–Choquet makes $f$ a harmonic orientation-preserving homeomorphism onto the disk; see the statement preceding Theorem A on p. 136 of the 2012 paper cited above. Equivalently, approximate $\chi$ uniformly by $(1-\eta)\chi+\eta t$, whose boundary maps are homeomorphisms. Their Poisson integrals are orientation-preserving diffeomorphisms by the usual theorem, so $J_f\ge0$ by convergence of derivatives. The boundary degree and the strict inequality $|f|<1$ in the interior show properness and degree one. Writing $f=h+\overline g$, the inequality $|g'|\le|h'|$ gives an analytic quotient $g'/h'$ after removal of zeros. The quotient cannot have modulus one in the interior, since that would make it a unimodular constant and put the image in a line. At a zero of $h'$ of order $m$, the leading harmonic term of $f-f(z_0)$ is an orientation-preserving real-linear image of $(z-z_0)^{m+1}$, hence the local degree is $m+1$. Otherwise the local degree is one. All local degrees are positive and sum to one for each target value in the disk. This gives bijectivity and $h'\ne0$ in the disk. The map is continuous on the closed disk by the Poisson formula. Equation (4) gives its boundary derivative $i$ at $1$ for this unnormalized map.

## 2. Alternate the sign of the coanalytic derivative along the radius

Symmetry gives $f(\bar z)=\overline{f(z)}$, so $h'$ and $g'$ are real on the real radius. Write $Q_r(t)=1-2r\cos t+r^2$ and $\delta=1-r$. For $0<r<1$ set
\[
 A(r)=r^{-1}\partial_\theta\Im f(re^{i\theta})\big|_{\theta=0}.
\]
Differentiating the Poisson kernel gives
\[
 A(r)-1=\frac1{2\pi}\int_{-\pi}^{\pi}
   \frac{2(1-r^2)\sin t}{Q_r(t)^2}\,[\sin\chi(t)-\sin t]\,dt .
 \tag{6}
\]
Here the subtracted identity boundary data has $A(r)=1$. Both the kernel and its bracket are odd. For $0<t<t_0$ with any fixed sufficiently small positive $t_0$, and $1/2\le r<1$, the kernel is positive and comparable to $\delta t/(\delta^2+t^2)^2$. It is $O(\delta)$ away from zero. Replacing $\sin\chi$ by $\sin\chi^{\rm base}$ makes an error $O(\delta\log(1/\delta))$ in (6): near zero (4) bounds the error inside brackets by $Ct^2$, and
\[
 \delta\int_0^{t_0}\frac{t^3}{(\delta^2+t^2)^2}\,dt
   =O(\delta(1+|\log\delta|)).
\]
The fixed far bump in (2) changes (6) by $O(\delta)$.

Use $r_j=1-\delta_j$. On the $j$-th band $[\delta_j,2\delta_j]$ the sine difference for (2) has sign $(-1)^j$, magnitude at most $C\epsilon_j\delta_j$, and magnitude at least $c\epsilon_j\delta_j$ on a subinterval of length comparable to $\delta_j$. This follows from the fixed bump and the mean-value theorem for sine at small arguments. Its integral in (6) has sign $(-1)^j$ and absolute value between two positive constants times $\epsilon_j$. For $i<j$ the $i$-th band's absolute contribution is at most $C\epsilon_i\delta_j/\delta_i$, by using the bound $C\delta_j/t^3$ for the kernel. For $i>j$ it is at most $C\epsilon_i (\delta_i/\delta_j)^3$, by using $Ct/\delta_j^3$. The respective sums are bounded by $Cj\delta_j/\delta_{j-1}$ and $C(\delta_{j+1}/\delta_j)^3$, both $o(\epsilon_j)$; the interpolation error is also $o(\epsilon_j)$. Therefore for all large $j$,
\[
 \operatorname{sign}(A(r_j)-1)=(-1)^j,\qquad
 c\epsilon_j\le|A(r_j)-1|\le C\epsilon_j.
 \tag{7}
\]

In the normal direction,
\[
 f_r(r)=\operatorname{Re}f_r(r)=\beta(\chi)+O(\delta)=1+O(\delta).
 \tag{8}
\]
Here the radial derivative is real by symmetry. To verify the error, write $x=1-\cos t$. The derivative of the Poisson kernel is
\[
 \partial_r P_r(t)=\frac{2\delta^2-2(1+r^2)x}{(\delta^2+2rx)^2}
\]
and its limit for fixed $t\ne0$ is $-1/x$. In its integral we may multiply by $\cos\chi(t)-1$, since the integral of $\partial_r P_r$ alone is zero. By (4) this factor has modulus at most $Cx$ for all $t$. For $|t|\ge\delta$, $\left|\partial_rP_r+1/x\right|\le C(\delta/x+\delta^2/x^2)$, by direct subtraction and $x\gtrsim\delta^2$. Its weighted integral is $O(\delta)$, using $\int_{\delta\le |t|\le\pi}dt/x=O(1/\delta)$. For $|t|<\delta$, the integral of $Ct^2|\partial_rP_r|$ is $O(\delta)$ by the bound $C/\delta^2$; the contribution of the limiting integrand is $O(\delta)$ too. This proves (8).

On the real radius $A=h'-g'$ and $f_r=h'+g'$, so by (7)–(8), $g'(r_j)$ has alternating sign and magnitude at least $c'\epsilon_j$, while $h'(r_j)\to1$. It follows that the analytic dilatation $\omega=g'/h'$ has a real zero between each consecutive pair of sufficiently large $r_j$, and
\[
 |\omega(r_j)|\ge c''\epsilon_j .
 \tag{9}
\]

## 3. No singular inner factor

The crucial point is that the dilatation is not merely inner: it is a Blaschke product. We show that its radial modulus tends to one at every boundary point other than $1$. At such a point rotate input and output so the point and its boundary value are both $1$. Denote the local lifted argument by $\sigma(t)$ with $\sigma(0)=0$; the rotated $\partial_r$ and $\partial_\theta$ computed below are evaluated on that radius. All local claims about $|\omega|$ are invariant under these rotations. On that radius let
\[
 X=r h'(r),\qquad Y=r\overline{g'(r)}.
\]
Thus $r f_r=X+Y$ and $f_\theta=i(X-Y)$.

If the point lies in an open plateau of (3), the boundary function is constant on a neighborhood, so $f_\theta(r)\to0$ (differentiate the Poisson convolution of its bounded variation boundary values; the derivative measure is supported away from this neighborhood). The outward normal derivative $\operatorname{Re} f_r(r)$ tends to the positive number $\frac1{2\pi}\int (1-\cos\sigma(t))/(1-\cos t)\,dt$. This follows by differentiating the Poisson integral and dominated convergence, since the integrand vanishes locally and is nonnegative and positive on some interval off the plateau. Therefore $|X|$ stays bounded below and $X-Y\to0$, which gives $|Y|/|X|\to1$.

Every remaining point other than $1$ belongs to a Cantor support in a single cell or is an endpoint of a pair of neighboring cells, including the parameter seam at $\pi$. The local argument is $\gamma$-Hölder, so $1-\cos\sigma(t)=O(|t|^{2\gamma})$. Both $\operatorname{Re} f_r(r)$ and $\operatorname{Re} f_\theta(r)$ are bounded as $r\uparrow1$: subtract the constant boundary real part $1$, and use the bound $C/(\delta^2+t^2)$ for the absolute derivatives of the Poisson kernel and the integrability of $|t|^{2\gamma-2}$. The angular derivative of the imaginary part is the Poisson integral of the signed Stieltjes measure $d(\sin\sigma)=\cos\sigma\,d\sigma$. On a fixed small arc this dominates $\frac12d\sigma$, whereas off that arc the kernel is $O(\delta)$ and the derivative measure has finite total variation. On $[-\delta,\delta]$ the kernel is at least $c/\delta$. By (1) the local measure of this interval is at least $c_0\delta^\gamma$, with $c_0>0$ depending on the cell and point. For endpoints one may use either adjacent Cantor cell. Consequently $\operatorname{Im} f_\theta(r)\to+\infty$. The two bounded derivatives give bounded $\operatorname{Re}(X+Y)$ and $\operatorname{Im}(X-Y)$, hence bounded $X+\overline Y$. Also $\operatorname{Re}(X-Y)\to+\infty$, so $|X|\to\infty$. It follows that $||X|-|Y||\le|X+\overline Y|=O(1)$ and again $|\omega(r)|=|Y|/|X|\to1$.

Thus $\omega$ is inner by its radial modulus at almost every boundary point. In its canonical factorization, the positive singular measure of the singular inner factor can only be supported at $1$. Indeed the Poisson integral of any finite positive singular measure tends to $+\infty$ radially almost everywhere for that measure, by the differentiation theorem (the radial Poisson kernel at depth $\delta$ bounds the measure/length ratio on the arc of radius $\delta$ from below), and the Blaschke factor has modulus at most one. This irreconcilably conflicts with radial modulus one at every other point. A positive atom of mass $b$ at $1$ would give $|\omega(r)|\le\exp[-b(1+r)/(1-r)]$ on the real radius, contradicting (9) since $\delta_j|\log\epsilon_j|\to0$. The singular measure is therefore zero. By §2 the remaining Blaschke product has infinitely many zeros approaching radially.

Finally the unique preimage $s=f^{-1}(0)$ is real by symmetry, and $f$ is strictly increasing on the real diameter because its endpoint values are $-1,1$. Its derivative there is strictly positive since $|h'|>|g'|$ and that derivative is $h'+g'$ with both real; thus $h'(s)>0$. Precompose by $\psi(z)=(z+s)/(1+sz)$, a real disk automorphism fixing $1$. It preserves the real radius near $1$ and the Blaschke property (precomposition of each Blaschke factor gives another such factor up to phase, with the transformed zeros still satisfying the Blaschke condition). The new map has $f(0)=0$, $f_z(0)>0$, and its angular boundary derivative at $1$ is $i\psi'(1)\ne0$. The map remains a continuous normalized disk-to-disk GRM with the claimed zeros.
