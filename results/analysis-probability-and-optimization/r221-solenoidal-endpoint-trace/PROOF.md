# The endpoint trace inequality for solenoidal charges

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r221.md)

## 1. Statement

Let $d\ge2$, and let $K:\mathbb R^d\setminus\{0\}\to\mathbb R^d$ be $C^2$ and positively homogeneous of degree $-1$. Write

$$
T_\epsilon F(x)=\int\chi(|x-y|/\epsilon)K(x-y)\cdot dF(y),
\qquad T_*F=\sup_{\epsilon>0}|T_\epsilon F|,
$$

where $\chi$ is smooth, increasing from $0$ to $1$ on $[1,2]$, constant outside. Sharp truncation replaces this weight by $\mathbf1_{|x-y|>\epsilon}$. Let $\nu$ be a positive Radon measure with $M=\sup_{x,r}\nu(B(x,r))/r<\infty$.

**Theorem.** The condition

$$
[K(e)+K(-e)]\cdot e=0\qquad(e\in S^{d-1}) \tag{1}
$$

is necessary and sufficient for

$$
\int |K*F|\,d\nu\le C_K M\,|F|(\mathbb R^d)
\qquad(\operatorname{div}F=0) \tag{2}
$$

uniformly over finite vector measures $F$ and such $\nu$. For sufficiency, both smooth and sharp radial truncations have limits $\nu$-almost everywhere and these limits agree; this principal value is the trace meant in (2). In fact

$$
\int T_*F\,d\nu\le C_{K,\chi} M\,|F|(\mathbb R^d). \tag{3}
$$

The trace agrees with ordinary convolution wherever absolutely convergent (in particular Lebesgue-a.e.). We do not assert absolute integrability in $y$ on the singular trace set, or (3) for the sharp maximal truncation.

The bound uses the radial principal value as an explicitly specified representative of the convolution. Equality of two distributions alone need not identify their traces on singular target measures.

## Prior work and what is new

This is [Raiță–Spector–Stolyarov, Potential Analysis 59 (2023), Conjecture 1.6, p. 2097](https://link.springer.com/content/pdf/10.1007/s11118-022-10008-x.pdf#page=5), with the journal's symmetrization. The [2021 preprint, p. 4](https://arxiv.org/pdf/2109.02029v1#page=4) writes the stronger condition $K(e)\cdot e=0$, which is not necessary, as the odd kernel $x/|x|^2$ illustrates.

The paper notes necessity and proves an above-endpoint Riesz-potential bound in Theorem 1.4. [Stolyarov, Theorem 7.18 and following discussion](https://ems.press/content/serial-article-files/49823#page=28) treats a martingale model and separately describes the Euclidean question. Here the main assertion is sufficiency for Euclidean charges, including the **even** tangential component. The geometric decomposition, odd-kernel estimates and traveling-salesman bound used below are prior results.

### Necessity and plan

Necessity follows even for targets separated from the source. Take $F$ to be the oriented boundary of a unit square with one edge traversed from $0$ to $e$, and take arclength on $[e/4,3e/4]+\delta u$ with $u$ normal to that edge and pointing out of the square in its plane. The other sides contribute $O(1)$. The contribution of the chosen edge is

$$
[K(e)+K(-e)]\cdot e\ \log(1/\delta)+O(1)
$$

uniformly on the target: omit axial distances below $\delta$ at bounded cost and integrate the error $O(\delta/s^2)$ at distances $s\ge\delta$. This also works with the source mollified at scale $o(\delta)$.

The case $M=0$ is trivial. Normalize $M=1$. The hard part is the even component, a tangential one-form. We subtract the differential of an angular function varying with the dyadic chord of the **target** parameter interval. The error over the source curve is summable by a geometric and a parametric square estimate. Changes of the angular function itself produce a martingale transform, because a localized longitudinal flux varies only by the flatness of the curve.

## 2. Loop superposition

We will use closed $1$-Lipschitz curves $\gamma:[0,L]\to\mathbb R^d$, $0<L<\infty$, satisfying

$$
\sigma=\gamma_\#(dt),\qquad \sigma(B(x,r))\le Ar,\qquad
G=\gamma_\#(\gamma'(t)\,dt), \tag{4}
$$

with an absolute $A\ge1$. Thus $|G|\le\sigma$, $\operatorname{div}G=0$, and $G(\mathbb R^d)=0$. We do **not** require unit speed or injectivity.

There is an exact measure superposition

$$
F=\int \frac{G}{L}\,d\pi(L,\gamma),
\qquad \pi\ge0,\quad \|\pi\|\le 2 |F|(\mathbb R^d). \tag{5}
$$

Here is the compactness detail, useful for principal values. By [Chen–Goodman–Hernandez–Spector, Theorem 1.1 and (1.1)](https://arxiv.org/pdf/2502.09871#page=2) with parameter $1/2$, there are finite positive sums of $G/L$ converging weak-star to $F$ with sums of coefficients at most $2 |F|(\mathbb R^d)$. Crucially, that theorem bounds **occupation** in (4), not merely $|G|$. One can apply it first to smooth mollifications $f$ of $F$: $(a,b)\mapsto\int a\, f\cdot\nabla b$ on bounded Lipschitz $a$ and Lipschitz $b$ defines a metric current of mass at most $\|f\|_1$ and zero boundary. Indeed uniformly Lipschitz pointwise convergence of $b$ gives weak-star convergence of gradients, locality is direct, and the divergence identity extends to Lipschitz tests by smooth approximation and cutoffs at infinity (subtract the value at zero). Testing with coordinate $b$ and compactly supported Lipschitz $a$, then diagonalizing over a countable dense family, gives the asserted weak-star convergence.

Topologize the parameters by $L$ and the uniform topology on $\gamma(L\,\cdot)$ on $[0,1]$. Where $L,1/L,|\gamma(0)|$ are bounded by a fixed constant the parameter set is compact by Arzelà–Ascoli; (4) passes by the open-ball inequality. The space is locally compact and second countable. Pairing $G/L$ with any compactly supported continuous test field is continuous (rescaled derivatives converge weak-star locally in parameter space) and vanishes at infinity. Indeed at small $L$ use closure and uniform continuity; at large $L$ use (4) on a ball containing the support; otherwise escaping initial points give zero. Taking a vague subsequential limit of the coefficient measures gives (5). This is an integral, not necessarily a countable sum. Pairings and their integrals extend to bounded Borel test fields by the monotone class argument.

Fix a loop and put $\Gamma=\gamma([0,L])$. We prove

$$
\int T_*G\,d\nu\lesssim L, \tag{6}
$$

and a.e. convergence for this loop. Constants may depend on $A,d,K,\chi$ throughout. All integrals over the parameter are with respect to Lebesgue measure. In addition to (4), for $x\in\Gamma$,

$$
\sigma(B(x,r))\ge \min(r,L)
$$

by following the curve periodically from a preimage of $x$. In particular $\sigma$ is 1-AD regular and uniformly rectifiable: the periodic continuation on a parameter interval of radius $r\le\operatorname{diam}\Gamma$ gives a Lipschitz image capturing at least $r$ of the measure in the ball. Also $\nu|_\Gamma\lesssim\mathcal H^1|_\Gamma\le \sigma$, the last inequality by the Lipschitz map from the parameter.

## 3. On-curve estimates: odd part and square budgets

We first prove

$$
\int_0^L T_*G(\gamma(t))\,dt\lesssim L \tag{7}
$$

and convergence of the smooth truncations there. For odd $K$, [Mas–Tolsa, Theorem 1.1](https://arxiv.org/pdf/1504.07035#page=2) applied componentwise to $dG/d\sigma$ gives an $L^2(\sigma)$ bound $O(\sqrt L)$ for the $3$-variation of the **sharp** truncations. This controls their supremum (they vanish for large radii), and implies pointwise convergence $\sigma$-a.e. Smooth truncations are averages of sharp ones. This proves (7) for this part. That theorem is used only on the uniformly rectifiable source, not for arbitrary $\nu$.

Henceforth $K$ is even and $K(z)\cdot z=0$. Let $r_n=2^{-n}L$ for $n\ge0$. Use the dyadic partition of $[0,L]$ into intervals $I$ of length $r_n$ (ignore endpoints) and denote by $I_n(t)$ the containing interval. Write

$$
v_I=\frac{\gamma(b)-\gamma(a)}{|I|}\quad (I=[a,b]),\qquad
v_n(t)=v_{I_n(t)},\qquad b_I=|v_{I_{\rm left}}-v_I|=|v_{I_{\rm right}}-v_I|.
$$

The $v_n$ are the dyadic martingale of $\gamma'$, so

$$
\sum_I |I| b_I^2\le L,\qquad
\sum_{I:\ |v_I|<c}|I|\lesssim L,\quad c=(2A)^{-1}. \tag{8}
$$

Indeed if $D_I$ is the maximum distance between $\gamma$ and its linear interpolant on $I$ at corresponding times, divided by $|I|$, successive midpoint refinements give

$$
D_I\le\tfrac12\sum_{j\ge0}2^{-j}
\max_{J\subseteq I,\ |J|=2^{-j}|I|} b_J .
$$

The $\ell^2(|I|)$ norm of the $j$th maximum is at most $2^{j/2}\sqrt L$ by bounding its square by the sum of squares. Hence $\sum |I|D_I^2\lesssim L$. By (4), $|I|/A\le\operatorname{diam}\gamma(I)\le |I|(|v_I|+2D_I)$, proving (8).

For $x\in\Gamma$ use the geometric flatness

$$
\beta_n(x)=\inf_{\ell\ \text{affine line}}
\sup_{y\in\Gamma\cap B(x,20r_n)}\frac{\operatorname{dist}(y,\ell)}{r_n}.
$$

The necessary half of the Jones–Okikiolu traveling salesman theorem gives

$$
\sum_{n\ge0}\int \beta_n^2\,d\sigma\lesssim L. \tag{9}
$$

Indeed use spatial dyadic cubes $Q$ of side $r_n$ after a common rescaling, bound $\beta_n(x)$ for $x\in Q$ by a constant times the Jones number for $50Q$, and use $\sigma(Q)\lesssim r_n$. See [Badger–Schul, Theorem 2.2 and Corollary 2.3](https://arxiv.org/pdf/1307.0804#page=6) for the precise form with fixed cube enlargement; $\Gamma$ is connected and $\mathcal H^1(\Gamma)\le L$.

## 4. The angular differential

Fix $t$, $x=\gamma(t)$, $n\ge1$, $r=r_n$. Choose a smooth radial cutoff $\psi$ equal to $0$ on $[0,c/2]$ and $1$ on $[c,\infty)$. Put

$$
k(v)=\psi(|v|)K(v/|v|),\quad k(0)=0,\quad k_n=k(v_n(t)),\quad H(z)=z/|z|,
$$

$$
\chi_r(z)=\chi(|z|/r),\quad \eta_r=\chi_r-\chi_{2r},\qquad
V_r(x)=\int \frac{\chi'(|x-y|/r)}{r}\,H(x-y)\otimes H(x-y)\ dG(y).
$$

Here the tensor acts as a matrix on the vector measure. Thus $\|k\|_{C^2(|v|\le1)}\lesssim1$, $|V_r|\lesssim1$. Use $z=x-y$ and write $W(z)=K(z)-\nabla_z(k_n\cdot H(z))$. Integration of a gradient against the closed curve gives

$$
T_rG(x)-T_{2r}G(x)
=E_n(t)- k_n\cdot (V_r(x)-V_{2r}(x)),
\qquad
E_n(t)=\int \eta_r(z) W(z)\cdot dG(y). \tag{10}
$$

Indeed $\int\nabla_z[\chi_r(z) k_n\cdot H(z)]\cdot dG(y)=0$; the angular coefficient is held fixed in this integral. We claim

$$
\sum_{n\ge1}\int_0^L |E_n(t)|\,dt\lesssim L. \tag{11}
$$

By (4), $|E_n|\lesssim1$, so by (8) discard targets with $|v_n|<c$. Otherwise set $e=v_n/|v_n|$, $\beta=\beta_n(x)$, and let $P$ denote projection onto $e^\perp$. The two endpoints of $\gamma(I_n(t))$ lie within $r$ of $x$ and are at least $cr$ apart. Comparing their chord with the approximating line shows

$$
|P(y-x)|\lesssim \beta r\quad(y\in\Gamma\cap B(x,20r)).
\tag{12}
$$

Indeed the sine of the angle is at most $2\beta/c$, with the trivial bound used if necessary. The same tube contains convex combinations of these points.

Regard $\omega=\eta_r W\cdot dz$ as a one-form supported in $r\le |z|\le4r$. On that shell in the tube (12),

$$
|W|\lesssim\beta/r,\qquad |W\cdot e|\lesssim\beta^2/r,\qquad
|d\omega_z(u,w)|\lesssim r^{-2}(|Pu|+\beta |u|)|w|. \tag{13}
$$

For the first two bounds, $k_n=K(e)$ and the angular differential agrees with $K$ on both rays $\pm e$ by evenness and tangency; $W$ is itself orthogonal to $z$. For the last bound, the radial vector annihilates $d(K\cdot dz)$ since $D_z K(z)=-K(z)$ by homogeneity and $z\cdot D_w K(z)=-K(z)\cdot w$ by tangency. Thus the first argument of this two-form can be projected transverse to $z$, at cost at most $|Pu|+C\beta |u|$. The subtracted gradient contributes no exterior derivative and the cutoff derivative costs $O(\beta/r^2)$.

Approximate the source $s\mapsto x-\gamma(s)$ by the inscribed polygon of parameter mesh $r$. Its integral of $\omega$ equals the analogue of $-E_n$. Only $O(1)$ chords can meet the support: their whole parameter subarcs are within $6r$ of $x$, so use (4). Each chord has transverse displacement $O(\beta r)$ by (12), and therefore contributes $O(\beta^2)$ by (13).

Now refine all source chords by successive bisections. At depth $j\ge0$ let $J$ have length $h=2^{-j}r$ and let $J^{(i)}$ be its $i$th dyadic ancestor. If the triangle replacing that chord meets the annulus, then its three vertices and all source points on $J^{(j)}$ are within $7r$ of $x$. The transverse part of the parent-scale slope $v_{J^{(j)}}$ is $O(\beta)$ by (12), whence

$$
|Pv_J|\lesssim \beta+B_{J,j},\qquad
 B_{J,j}=\sum_{i=1}^{j} b_{J^{(i)}} .
$$

The triangle is spanned by the chord of vector $-h v_J$ and the midpoint deviation of length $h b_J/2$, up to adding half the chord. Stokes' theorem and (13) bound the change by

$$
C\,2^{-2j} b_J(\beta+B_{J,j}). \tag{14}
$$

The polygonal integrals converge to the curve integral by uniform convergence and $L^1$ convergence of the interpolant derivatives.

For clarity, at each fixed $j$ give the product $b_J(\beta+B_{J,j})$ in (14) weight $2^{-2j}$, over $n\ge1,J$ at mesh $2^{-j}r_n$ and targets $t$ with $|\gamma(t)-\gamma(\inf J)|\le 7r_n$. With that weight and index set:

* The sum-integral of $b_J^2$ is $\lesssim 2^{-j}L$ by (4), since $2^{-2j}r_n=2^{-j}|J|$, and (8).
* The same bound holds for every $b_{J^{(i)}}^2$, $1\le i\le j$, by grouping descendants, so the bound for $B_{J,j}^2$ is $O(j^2 2^{-j}L)$.
* The bound for $\beta_n(\gamma(t))^2$ is $O(2^{-j}L)$ by (9): for given $n,t$ at most $C 2^j$ such $J$ occur, since their subarcs stay in the ball of radius $8r_n$.

Cauchy–Schwarz gives $O((1+j)2^{-j}L)$ after integration and summation at depth $j$. Together with the initial polygon estimate and (9), this proves (11).

## 5. The annular flux and its predictable part

We record two bounds for $r=r_n$, $x\in\Gamma$, $x'\in\Gamma\cap \overline B(x,r)$:

$$
|V_r(x)-V_r(x')|\lesssim \beta_n(x), \qquad
|k_n(t)\cdot V_r(\gamma(t))|\lesssim \beta_n(\gamma(t))
\quad\text{if } |v_n(t)|\ge c. \tag{15}
$$

The second is immediate from (12), since $k_n$ is perpendicular to $e$. For the first take a direction $a$ of a best approximating line, with $\beta=\beta_n(x)$. We may take $\beta<1/10$ by boundedness of $V_r$. In coordinates $y=x+sa+w$ with $w\perp a$, the source in $B(x,20r)$ lies in $|w|\le 2\beta r$. Write $x'=x+s'a+w'$. Put $p_r(s)=\chi'(|s|/r)/r$ and take a smooth $\theta(w)$ equal to one for $|w|\le r$ and zero for $|w|\ge2r$. Then $V_r(x),V_r(x')$ differ by $O(\beta)$ from, respectively,

$$
(a\otimes a)\int p_r(s)\,\theta(w)\,dG(y),\qquad
(a\otimes a)\int p_r(s-s')\,\theta(w)\,dG(y).
$$

Indeed both the original and the model integrands are localized in $B(x,5r)$ and replacing transverse coordinates by zero costs $O(\beta/r)$ pointwise by smoothness at scale $r$. These model vectors are **equal**. The function $p_r(s)-p_r(s-s')$ has a primitive $P$ vanishing outside $[-3r,3r]$, since its integral is zero. Test $\operatorname{div}G=0$ with $P(s)\theta(w)$: the term containing $\nabla\theta$ vanishes on the support of $G$. This proves (15).

Abbreviate $V_n=V_{r_n}(\gamma(t))$. Summing (10), using $T_LG(\gamma(t))=V_0=0$, gives

$$
T_{r_N}G(\gamma(t))=
\sum_{n=1}^N E_n(t)-k_N\cdot V_N
+\sum_{n=1}^{N-1}(k_{n+1}-k_n)\cdot V_n. \tag{16}
$$

The boundary term is bounded and tends to zero a.e. by (8), (9), (15). In the last sum Taylor expand $k$ at $v_n$ and replace $V_n$ by its average $\bar V_n$ on $I_n(t)$. The total error in absolute sum has integral $\lesssim L$: by (15) the summands of the error are bounded by

$$
C\big(|v_{n+1}-v_n|^2+|v_{n+1}-v_n|\beta_n(\gamma(t))\big),
$$

so use (8), (9). What remains is the martingale with differences

$$
\bar V_n\cdot Dk(v_n)(v_{n+1}-v_n).
$$

Both coefficients are bounded and measurable at level $n$. The martingale has $L^2(dt)$ norm $O(\sqrt L)$ by orthogonality and (8), hence converges almost everywhere, and its maximum has integral $O(L)$ by Doob's inequality. By (11) this proves dyadic convergence and the bound in (7) for dyadic truncations. Intermediate radii differ by a bounded amount by (4), proving (7) in full.

## 6. Radial limits on a loop and arbitrary targets

Here are details justifying agreement of all radial limits. For $\sigma$-a.e. $x$, the blown-up measures

$$
r^{-1}(y\mapsto(y-x)/r)_\#(\sigma,G)
\ \longrightarrow
(m,\lambda a)\,\mathcal H^1|_{\mathbb R a}
\quad\text{locally weakly as } r\downarrow0, \tag{17}
$$

where $a$ is a unit tangent and $\lambda$ may have either sign or vanish. Indeed $\sigma$ is equivalent to $\mathcal H^1|_\Gamma$ with bounded densities by (4) and the reverse domination in Section 2. Apply the approximate tangent theorem for rectifiable sets and differentiation of the two densities with respect to $\mathcal H^1|_\Gamma$. The vector density is tangential: equivalently, test the divergence-free identity on the limiting constant vector times the line, which forces the transverse component to vanish. Thus self-overlaps cause no common-orientation assumption.

The difference of any two smooth or sharp truncations at radii between $r$ and $2r$ tends to zero uniformly in those radii at points of (17). After scaling, this pairs a bounded kernel on a fixed annulus with the blown-up vector measure. Along any sequence one can pass to converging radius ratios; the possible jumps for sharp cutoffs are on spheres of zero limiting scalar measure, with errors controlled by the scalar measures in (17). The limiting pairing vanishes: the radial weight is even, and (1) cancels the two rays. This proves agreement and a.e. existence as claimed for each loop on $\Gamma$, by the dyadic convergence and the odd part. Off $\Gamma$ convergence is automatic, so it holds $\nu$-a.e. for the fixed loop.

To transfer (7) to (6), first consider $\operatorname{dist}(x,\Gamma)>L$. Using $G(\mathbb R^d)=0$ and the derivative bound $C|z|^{-2}$ for every smoothly truncated kernel gives

$$
T_*G(x)\lesssim L^2/\operatorname{dist}(x,\Gamma)^2.
$$

Indeed expand around any point of the loop, using $\operatorname{diam}\Gamma\le L/2$. Integrate by annuli to get $O(L)$. The region within distance $L$ has $\nu$-measure $O(L)$, and (7) controls its part on $\Gamma$.

For $0<\delta=\operatorname{dist}(x,\Gamma)\le L$, take a closest $z\in\Gamma$. For every $w\in\Gamma\cap B(z,\delta)$ and $\epsilon>0$,

$$
|T_\epsilon G(x)-T_{\max(\epsilon,\delta)}G(w)|\lesssim1. \tag{18}
$$

Within $8\delta$ of $x$ use the distance and cutoff and (4); farther away use the kernel derivative bound with displacement $\le2\delta$ and sum annuli (the two cutoff radii are either identical or inactive there). Consequently when $T_*G(x)>\tau+C$, the entire $\Gamma\cap B(z,\delta)$ is in $\{T_*G>\tau\}$. From these balls choose a disjoint subfamily by the usual covering lemma, so each discarded ball meets a selected ball of at least half its radius. Sixfold enlargements of the selected balls cover the corresponding $x$, including boundary points. Each enlarged ball has $\nu$-measure $O(\delta)$ while the selected ball has $\sigma$-measure at least $\delta$. Hence the near, off-curve level set has $\nu$-measure at most $C'\sigma\{T_*G>\tau\}$. Layer-cake and (7) finish (6).

## 7. Passing to the full charge

From (5), (6), Tonelli and the triangle inequality,

$$
\int\!\int L^{-1}T_*G(x)\,d\pi\,d\nu(x)\lesssim\|\pi\|.
$$

This proves (3). For $\nu$-a.e. $x$, the smooth limits exist for $\pi$-a.e. loop and the displayed inner integral is finite, so dominated convergence gives the full smooth limit at $x$. Measurability here follows also by taking countable dense radii, using continuity for smooth and right continuity for sharp truncations.

For the sharp limits, write $D_\epsilon$ for sharp minus smooth truncation at radius $\epsilon$. For the part of (5) with $L\ge 1/m$, (4) gives $|D_\epsilon G|/L\lesssim m$, uniformly in $x,\epsilon$. Hence the same Fubini and dominated convergence argument gives zero limit for this difference for each integer $m\ge1$. Let $R_m$ be the remaining charge from $L<1/m$, so $|R_m|(\mathbb R^d)\le \pi\{L<1/m\}\to0$. Then

$$
\sup_{\epsilon>0}|D_\epsilon R_m(x)|
\lesssim\sup_{\rho>0}|R_m|(B(x,\rho))/\rho .
$$

The right side exceeds $\tau$ on a set of $\nu$-measure at most $C |R_m|(\mathbb R^d)/\tau$, by the disjoint-ball covering lemma and linear growth. Outside the union of the null sets for the long-loop parts, the limsup of $|D_\epsilon F(x)|$ as $\epsilon\downarrow0$ is bounded by these maximal errors for **every** $m$. Letting $m\to\infty$ gives zero limsup $\nu$-a.e., not just convergence in measure. This proves (2) and the assertions on representatives. $\square$

## Reproducibility

The proof is analytic. It does not use computer calculations or a finite search.
