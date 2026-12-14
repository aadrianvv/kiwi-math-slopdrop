# Small meromorphic targets and one full deficiency

Research draft. Corollary of [the strong critical estimate](ENDPOINT.md) via the potential-theoretic inequality of Eremenko–Sodin. Let $p=p_*$ be the exponent in [the spectrum characterization](SPECTRUM.md).

Let $f$ be transcendental meromorphic on the plane. Consider **all** meromorphic targets $a$ with $T(r,a)=o(T(r,f))$ as $r\to\infty$, and also the constant $\infty$. For finite-chart targets write
$$
 \delta(a,f)=1-\limsup_{r\to\infty}\frac{N(r,0;f-a)}{T(r,f)}
  =\liminf_{r\to\infty}\frac{m(r,1/(f-a))}{T(r,f)},
$$
by the first main theorem. Use the usual pole count for $\infty$.

**Corollary.** Suppose $f$ has lower order at most $B<\infty$ and **at least one** of these targets has deficiency one. Then
$$
 \sum_a\delta(a,f)^p\le C_B .
 \tag{1}
$$
In particular this applies to every transcendental entire function of bounded lower order, regardless of the sum of its finite deficiencies. The power cannot be lowered, even using just constant targets in the entire case. We do not assert this power for arbitrary meromorphic functions without a full deficiency.

The full-sum classification for small meromorphic targets is classical: [Eremenko–Sodin, Theorem 1](https://www.math.purdue.edu/~eremenko/Springer/maxdef.pdf). Here it is their **Theorem 2**, a local inequality for Riesz charges, that allows the sharp annular estimate to be applied without an a priori assumption on the total sum. For constructions with moving entire targets compare [Russakovskii, Theorems 1–2](https://doi.org/10.1215/ijm/1255986017) and [the lower examples here](SPECTRUM.md).

## 1. Normalization

We can suppose $\delta(\infty,f)=1$, or equivalently $N(r,\infty;f)=o(T(r,f))$. Indeed if the full deficiency is at a finite-chart target $a_0$, replace $f$ and the targets by their transforms under the pointwise fractional linear map $w\mapsto 1/(w-a_0)$. The transformed characteristic of $f$ is $(1+o(1))T(r,f)$, and the other targets are still small. For clarity, normalized angular means of $-\log[f,a]$, with $[\, ,\,]$ chordal distance of diameter one, give the same deficiencies under $\liminf$ after division by $T(r,f)$. This follows from the chordal formula, since for $a\ne\infty$ the difference from $\log^+(1/|f-a|)$ is bounded in absolute value by $C+2\log^+|a|$. Under the pointwise fractional linear change the chordal distances change by factors between $1/(C(1+|a_0|)^2)$ and $C(1+|a_0|)^2$, by the matrix formula for chordal distance and determinant of modulus one. This costs only $o(T(r,f))$ in angular mean. The relations are used away from the discrete singularities.

Take an arbitrary nonempty finite list $a_1,\ldots,a_m$ of pairwise distinct small meromorphic targets excluding $\infty$; our bound must not depend on the list. Let $R_j\to\infty$ satisfy
$$
 T(32R_j,f)\le 32^{B+1} L_j,\qquad L_j=T(R_j,f).
$$
Such a sequence exists by iteration if the opposite strict inequality were to hold on a tail. Fix radii $D_j\in[12R_j,16R_j]$ missing the poles. In the disk of radius $D_j$ use a finite Blaschke product $b_j$ canceling all poles of $f,a_1,\ldots,a_m$ there, taking the sum of their multiplicities at shared poles. Thus $|b_j|\le1$ and its boundary modulus is one.

For a fixed point $z_0$ away from all those poles,
$$
 \log |b_j(z_0)|=-o(L_j).
 \tag{2}
$$
In fact $-\log |b_j(z_0)|$ is a sum over poles $z$ of disk Green kernels
$\log|(D_j^2-\bar z z_0)/(D_j(z_0-z))|$. For $|z|>2|z_0|+1$ each is at most $\log(D_j/|z|)+O(1)$. Both the integrated counts at $D_j$ and the numbers of poles up to $D_j$ are $o(L_j)$ by the assumptions, using the counts at $32R_j$ for the latter. The remaining finite set costs $O(\log R_j)=o(L_j)$.

## 2. Limit functions and the minimum

On $|z|<4$, for $g=f$ or $g=f-a_i$ consider the subharmonic functions
$$
 v_{g,j}(z)=L_j^{-1}\log|b_j(R_jz)g(R_jz)|.
$$
Their upper bounds are uniform in the limit, depending only on $B$: the positive boundary log mean at $D_j$ is at most $T(D_j,f)+o(L_j)$, so use the Poisson bound. Also $v_{g,j}(z_0/R_j)\to0$ for fixed $z_0$ where all these $g$ are finite and nonzero by (2). Hence after a common subselection they have subharmonic limits $v_g$ in local $L^1$, with $v_g(0)\ge0$ by Hartogs' lemma. For any nonzero member $g$ of the list of targets and their pairwise differences, the same construction gives limit **zero**: the positive boundary mean is now $o(L_j)$, and use the maximum principle at zero. The estimates only have to hold with the given finite list fixed before taking the limit.

Write $v=(v_f)^+$ and $v_i=v_{f-a_i}$. We have
$$
 v_i^+=v,\qquad \max(v_i,v_k)=v\quad(i\ne k).
 \tag{3}
$$
Indeed take a further subsequence with pointwise convergence almost everywhere. The first equality follows by the triangle inequality in both directions since the cleared target has at most subexponential size. The second follows since the cleared difference of the two targets has normalized logarithm tending to zero, so both $v_i,v_k$ cannot be strictly negative. These equalities of subharmonic functions hold everywhere by shrinking means.

Put $h_0=v$ and $h_i=v-v_i$ for $i=1,\ldots,m$. By (3) they are nonnegative, with at most one nonzero at a point. They are differences of subharmonic functions with charges bounded above by $\mathcal L v$ where $\mathcal L=\Delta/(2\pi)$. Thus [Eremenko–Sodin, Theorem 2, p. 644](https://www.math.purdue.edu/~eremenko/Springer/maxdef.pdf#page=2) gives
$$
 \mathcal L\left(v+\sum_{i=1}^m h_i\right)
 \le 2\bigvee_{i=0}^m\mathcal L h_i\le 2\mathcal L v .
$$
It follows that
$$
 u=v-\sum_{i=1}^m h_i=\min_{1\le i\le m} v_i
$$
is subharmonic. The displayed representative agrees with shrinking means by its finite linear expression in the $v_i,v$; if any $v_i=-\infty$, its value and the limiting mean are both $-\infty$. In particular $u(0)\ge0$ and $\sup_{|z|\le3}u\le C_B$. The submean inequality bounds $\|u\|_{L^1(|z|\le 3)}$ in terms of $B$ alone.

## 3. Endpoint transfer

The open sets $\{v_i<0\}$ in $1<|z|<2$ are disjoint by (3) and their union is $\{u<0\}$, so each is a union of components. On the $i$-th such set $u=v_i$. At radii $s\in I=[4/3,5/3]$, the angular mean of $v_{f-a_i,j}^-$ is at least
$$
 \frac{m(sR_j,1/(f-a_i))}{L_j}\ge\delta(a_i,f)-o(1)
$$
by $|b_j|\le1$, monotonicity of $T$ and the definition of deficiency. Local $L^1$ convergence gives the same lower bound without error almost everywhere in $s$ for $v_i^-$. The essential-infimum version of [the endpoint annular theorem](ENDPOINT.md) now gives $\sum_{i=1}^m\delta(a_i,f)^p\le C_B$. Only the uniform upper and area bounds for $u$ enter its constant. Taking the supremum over all finite lists and adding the full deficiency proves (1).
