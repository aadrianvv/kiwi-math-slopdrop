# Reparametrization in the half-Sobolev space: the critical modulus, pairs, and translates

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r446.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

On $\mathbb T=\mathbb R/\mathbb Z$ write $H=W_2^{1/2}(\mathbb T)$, with seminorm
$$
[g]_H^2=\sum_{n\in\mathbb Z}|n|\,|\widehat g(n)|^2,
\qquad \widehat g(n)=\int_0^1g(t)e^{-2\pi int}\,dt.
$$
A modulus $\omega$ is continuous, nondecreasing and subadditive with $\omega(0)=0$. Write $\mathrm{Lip}_\omega$ for the class with modulus of continuity $O(\omega)$, and $F_\theta(t)=F(t+\theta)$.

**Theorem.**

1. Every complex $F\in\mathrm{Lip}_\omega$ admits a circle homeomorphism $h$ with $F\circ h\in H$ if and only if
$$
\int_0^1\frac{\omega(u)^2}{u^2}\,du<\infty .
\tag{1}
$$
In the divergent case one counterexample $F$ can be taken of analytic type (no negative frequencies), with modulus also $o(\sqrt u)$. Thus even two real little-Hölder-$1/2$ functions need not be brought into $H$ by a common change of variable.

2. For each fixed $\theta\ne0$ in $\mathbb T$, the same condition (1) is necessary and sufficient for **every real** $f\in\mathrm{Lip}_\omega$ to admit a common $h$ for $f$ and $f_\theta$. In the negative direction $f$ may depend on $\theta$ and again have modulus $o(\sqrt u)$.

3. For arbitrary $F\in C(\mathbb T)$, there is a common $h$ putting all $F_\theta$ into $H$ if and only if $F\in H$. In fact for $F\notin H$ and any fixed $h$ the set of $\theta$ with $F_\theta\circ h\in H$ is meagre.

**Questions and prior results.** [V. Lebedev, *The Bohr–Pál theorem and the Sobolev space* $W_2^{1/2}$, Studia Math. 231 (2015), 73–81, preprint pp.3 and 9](https://arxiv.org/pdf/1508.07167#page=9) gives a complex counterexample when $\limsup_{u\to0}\omega(u)/\sqrt u=\infty$ and asks about the critical modulus $\sqrt u$. [Lebedev, *The Sobolev space* $W_2^{1/2}$*: Simultaneous improvement of functions by a homeomorphism of the circle*, J. Math. Anal. Appl. 563 (2026), 130787, §5, items 1–3](https://arxiv.org/pdf/2511.07840#page=11) asks the two-real-function question at exponent $1/2$, the single prescribed translate question, and whether the analytic hypothesis can be removed in his Theorem 1. He proves the obstruction for the **whole** Hölder class, treats all translates of an analytic-type function and all probability convolutions of an arbitrary continuous function. The third argument below localizes his translation-averaging method and his phase estimate (Lemma 3). For one real target the classical positive improvement is not in question.

## 1. An invariant lower bound via winding

For a continuous closed curve $G:\mathbb T\to\mathbb C$ write $w_G(z)$ for its winding number off its image. We use the standard area argument
$$
\int_{\mathbb C\setminus G(\mathbb T)} |w_G(z)|\,dA(z)\le\pi [G]_H^2,
\tag{2}
$$
with equality, including infinite values, if $G$ is the boundary of a holomorphic function continuous on the closed disk and $G(\mathbb T)$ has area zero.

Indeed let $U$ be the Poisson extension to the disk $\mathbb D$. It is continuous up to the boundary. Termwise integration on subdisks of its harmonic expansion in $z^n$ and $\overline z^n$, then passage to the limit, gives
$$
\tfrac12\int_\mathbb D |\nabla U|^2\,dA=\pi [G]_H^2 .
$$
Here the squared gradient sums both real components. Almost every value off the boundary image is regular by Sard's theorem. Its preimages are compact in the open disk and finite by local invertibility. The winding number equals the sum of their local signs: one can take a disk of radius just below one enclosing the preimages with boundary loop homotopic off the given value to $G$, and excise small disks about the preimages. Thus its absolute value is bounded by their number. Integrating this count by change of variables gives at most $\int_\mathbb D|\det DU|\,dA\le\tfrac12\int_\mathbb D|\nabla U|^2\,dA$. For the counting formula one can disjointify a countable open cover of the regular set by inverse-function neighborhoods, then sum the local change-of-variables identities. The critical set contributes zero Jacobian. For a holomorphic extension all regular signs are positive and $\det DU=\tfrac12|\nabla U|^2$; if the boundary image is null, no area in the counting formula is lost. This proves (2).

The left side of (2) is invariant under any homeomorphic reparametrization, which changes winding at most by sign.

## 2. The exact modulus threshold

Recall the elementary comparison
$$
[g]_H^2\asymp\int_0^{1/2}\int_0^1
|g(t+u)-g(t)|^2\,dt\,\frac{du}{u^2}.
\tag{3}
$$
Apply Parseval and substitute $v=|n|u$ for each nonzero Fourier term; $\int_0^{|n|/2}\sin^2(\pi v)\,dv/v^2$ is bounded above and away from zero. Thus (1) implies membership itself and the identity works in assertions 1 and 2.

Suppose (1) diverges. By monotonicity, dyadic summation gives
$$
\sum_{j\ge1} b_j^2=\infty,\qquad
b_j=\min\{1,2^{j/2}\omega(2^{-j})\}.
$$
Indeed the uncapped squared sum diverges and capping preserves divergence. By monotonicity and subadditivity,
$$
b_j\le 2^{|j-k|/2} b_k .
\tag{4}
$$
Choose a set $K$ with
$$
\sum_{j\in K}b_j^2=\infty,\qquad b_j\le 2^{|j-k|/4} b_k\quad (j,k\in K).
\tag{5}
$$
If $b_j$ does not tend to zero, take an infinite subsequence in a positive multiplicative interval of ratio $2^{1/4}$. Otherwise choose the largest remaining $b_j$, keep its index, and discard all remaining $k$ with $b_k<2^{-|j-k|/4}b_j$. The procedure processes every positive entry, since only finitely many entries exceed any positive threshold. The square mass discarded at a step is $O(b_j^2)$, proving (5).

Take $c_j=0$ off $K$ and
$$
c_j=\frac{b_j}{\sqrt{1+\sum_{k\in K,\ k\le j} b_k^2}}\quad (j\in K).
$$
Then $c_j\to0$ but $\sum c_j^2=\infty$, by comparison with the successive logarithmic increments of the denominator squared (each increase of that square is at most one). Define
$$
P(z)=\sum_{j\ge1} 2^{-j/2}c_j z^{2^j},\qquad F(t)=P(e^{2\pi i t}).
$$
This converges uniformly on the closed disk and $[F]_H^2=\sum c_j^2=\infty$. For $2^{-k-1}<u\le2^{-k}$,
$$
\sup_{|v|\le u}\|F(\cdot+v)-F\|_\infty
\le C2^{-k/2}\sum_{j\in K} 2^{-|j-k|/2}c_j .
\tag{6}
$$
The sum tends to zero by geometric summability. It is also at most $C b_k$: on either side of $k$ start at the closest $j_0\in K$ on that side if it exists, bound $b_j$ by $2^{|j-j_0|/4}b_{j_0}$ via (5), and use (4) to bound $2^{-|j_0-k|/2}b_{j_0}\le b_k$. Hence (6) is $o(\sqrt u)$ and $O(\omega(u))$, the latter by subadditivity.

The boundary image has planar measure zero: the $N$ equal arcs of the parameter circle give a cover by $N$ sets of diameter $o(N^{-1/2})$. Therefore equality in (2) gives an infinite invariant area. No homeomorphism can put $F$ into $H$. This proves assertion 1. In the particular case $\omega(u)=\sqrt u$, one can simply use $c_j=(1+j)^{-1/2}$ throughout.

## 3. Forcing a single prescribed translate

Fix $\theta\ne0$. Choose a closed arc $I$ of positive length so short that it and $I+\theta$ have disjoint open neighborhoods of the form $J$ and $J+\theta$, with $I$ strictly inside $J$. Traverse $F-F(0)$ from §2 once on $I$ at constant parameter speed and put zero elsewhere, obtaining a continuous complex loop $L$. Its absolute winding integral is still infinite: the translation of the image preserves area and the extra time at the base point does not affect winding off the image. The fixed linear rescaling and zero extension preserve the two modulus bounds by subadditivity and vanishing at the endpoints.

Define
$$
f(t)=\operatorname{Re}L(t)+\operatorname{Im}L(t-\theta).
$$
This is real with both required modulus bounds. On $J$ we have $f(t)+i f(t+\theta)=L(t)$, since $J$ and $J+\theta$ are disjoint. If $f\circ h$ and $f_\theta\circ h$ are in $H$, so is their complex combination multiplied by a smooth cutoff on the **parameter** circle, supported in $h^{-1}(J)$ and one on $h^{-1}(I)$. This follows directly from (3) and boundedness. The product is exactly $L\circ h$, contradicting (2). This proves assertion 2.

## 4. All translates of an arbitrary continuous function

Fix $h$ and suppose the good shifts are nonmeagre. They form a countable union of closed sets $\{\theta:[F_\theta\circ h]_H\le m\}$ by continuity of the individual Fourier coefficients. Thus some nonempty open interval $I$ has
$$
[F_\theta\circ h]_H\le M \qquad(\theta\in I).
\tag{7}
$$
By a reflection of the parameter we may take $h$ increasing and use an increasing lift with $h(t+1)=h(t)+1$.

We show $F$ is locally in $H$ at every point $x_0$. This is immediate if $F$ is constant in a neighborhood. Otherwise choose $\theta_0\in I$, $u_0=x_0-\theta_0$ and $h(t_0)=u_0$ modulo one. Some smooth test function $\rho$ supported in $I$ makes
$$
B(u)=\int \rho(\theta)F(u+\theta)\,d\theta
\qquad\text{satisfy}\qquad B'(u_0)\ne0 .
$$
Indeed otherwise the distributional derivative of $F$ would vanish on $u_0+I$. By (7) and the integral triangle inequality $B\circ h\in H$. A real projection of the smooth $B$ has derivative bounded away from zero near $u_0$. Consequently on a small interval $J$ around $t_0$,
$$
|h(t)-h(s)|\le C|B(h(t))-B(h(s))|\qquad(t,s\in J)
$$
in the local lift. In particular $h$ has finite local double integral (3) on $J\times J$ with denominator $|t-s|^2$.

Choose a nonzero smooth real $\eta$ compactly supported in $J$ and a smooth cutoff $\chi$ equal to one near $x_0$. Shrinking the supports near $t_0$ and $x_0$, ensure
$$
x-h(t)\in I\quad(x\in\operatorname{supp}\chi,\ t\in\operatorname{supp}\eta).
$$
Put $G=\chi F$. The functions $\eta(t)G(h(t)+\theta)$ vanish for $\theta\notin I$ and have uniformly bounded $H$ seminorm for $\theta\in I$. Indeed on $J$ the product difference is bounded by a constant times the sum of $|t-s|$, $|h(t)-h(s)|$ and $|F_\theta(h(t))-F_\theta(h(s))|$. Pairs extending outside $J$ that contribute have a fixed positive separation because $\operatorname{supp}\eta$ lies strictly inside $J$.

Averaging in $\theta$ now gives
$$
\sum_{n\in\mathbb Z}|\widehat G(n)|^2
[\eta e^{2\pi inh}]_H^2<\infty.
\tag{8}
$$
Precisely, for each parameter frequency $k$, the $n$-th Fourier coefficient in $\theta$ of $\int\eta(t)G(h(t)+\theta)e^{-2\pi ikt}\,dt$ is $\widehat G(n)\widehat{\eta e^{2\pi inh}}(k)$. Apply Parseval in $\theta$, weight by $|k|$ and sum by nonnegativity.

Finally we have the localized phase lower bound
$$
[\eta e^{2\pi inh}]_H^2\ \ge\ |n|\int_{\mathbb T}\eta^2\,dh.
\tag{9}
$$
For $g=\eta e^{2\pi inh}$ of finite seminorm, compute
$$
\lim_{v\downarrow0}\frac1v\operatorname{Im}\int_0^1 g(t+v)\overline{g(t)}\,dt
=2\pi\sum_k k|\widehat g(k)|^2
=2\pi n\int_{\mathbb T}\eta^2\,dh.
$$
The first evaluation follows by dominated convergence in the Fourier sum. For the second, use the sine of $2\pi n(h(t+v)-h(t))$: for fixed $n$ linearization costs $o(1)$ after integration and division by $v$, by uniform smallness of the increments and $\int_0^1(h(t+v)-h(t))\,dt=v$. Replace $\eta(t+v)$ by $\eta(t)$ by the same estimate. The positive measures $(h(t+v)-h(t))dt/v$ tend weakly to $dh$ by Fubini and uniform continuity of test functions. This proves (9), also trivial if the seminorm is infinite. The measure $dh$ charges every open interval, so the factor is strictly positive.

It follows from (8) that $G\in H$ and hence $F$ is locally in $H$ at $x_0$. A finite smooth partition of unity (using (3) for smooth multiplication) gives $F\in H$. Conversely if $F\in H$ the identity works for all translates. This proves assertion 3.
