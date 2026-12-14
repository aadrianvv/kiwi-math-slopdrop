# A gap in the possible planar Eulerian excursion exponents

**Proposed counterargument to [Aldous–Yu, *Random Eulerian Circuits* (2014), p. 4, display (4)](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=4), if the support is to be the full interval as indicated there.** This is not a claim against a mere assertion that the support is *contained* in that interval. The separate [problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/euler.html) suggests an $O(\log N)$ scale for short lengths in dimension two, which is not what (4) says.

Use the bidirected $N$-by-$N$ square torus, and the four excursions from the origin $o$ of a uniform Eulerian circuit. Let $r(\gamma)$ be an excursion's maximum torus $\ell^\infty$ distance from $o$, and $|\gamma|$ its length. For every $J_N\to\infty$ and $s_N=o(N)$ we prove
$$
 \begin{split}
 \Pr(\exists\gamma:\ J_N\le r(\gamma)\le s_N)&\to0,\\
 \Pr(\exists\gamma:\ J_N\le |\gamma|\le s_N)&\to0.                \tag{P1}
 \end{split}
$$
In particular **every** subsequential law of $\log L_2^{(N)}/\log N$, where $L_2^{(N)}$ is the second-longest length, is supported on
$$
 \{0\}\ \cup\ [1,2].
$$
It cannot have support $[0,2]$. We do not claim that this ratio converges, or identify the length scales between order $N$ and order $N^2$. Unlike the transient argument in [PROOF.md](PROOF.md), the proof uses no finiteness assertion about forests wired at $o$ and infinity.

## 1. Uniform comparison on an inner square

We prove that probabilities of **individual** excursions confined to an inner square of radius $R-1$ change by at most a factor $\exp(C(R/N)^\alpha)$ on replacing $N$ by any $M\ge N$, for absolute $C,\alpha>0$ and $2\le R\le N/100$. Here $R,N,M$ are integers, and we can take $N$ sufficiently large. This will apply even to excursions that leave highly irregular nonsymmetric residual graphs.

We use a uniformly chosen one of the four excursions. For any prescribed return trail $\gamma$ (no internal visit to $o$) the probability on $G=G_N$ is, by §2 of [PROOF.md](PROOF.md),
$$
 p_N(\gamma)=w_\gamma\frac{C_{F}(1)}{C_G(1)},\qquad F=G-\gamma.
$$
Here $w_\gamma$ is independent of $N$ once the trail lies in the specified inner square. For a balanced directed graph $F$ with nonisolated root $o$, remove isolates, let $L_F$ be outdegree minus adjacency, and let $L_F^{(o)}$ remove the $o$ row and column. Then $C_F(1)=\det L_F^{(o)}$ divided by the product of the nonroot outdegrees after removing isolates. The outdegree ratios in $p_N$ are independent of $N$. The root is still nonisolated, and if the nonisolated residual is disconnected, $p_N$ is zero for **all** larger sizes, since the exterior of the inner square is connected and intact. Otherwise $L_F^{(o)}$ is invertible. Indeed, on real vectors with value zero at $o$ the quadratic form is half the sum over arcs of squared differences, by balance.

Write $B$ for the boundary of $[-R,R]^2$, i.e. the vertices of norm $R$. Put all edges with both ends in this square in the interior, including those along $B$. All other edges belong to the exterior; both parts separately are balanced, before or after deletion. Eliminate the nonboundary vertices of each from the grounded Laplacian, taking Schur complements. On the interior side the root is grounded, and each component touches $B$; the block being eliminated is invertible by the same energy identity with zero boundary values. On the exterior side this holds by connectivity. Thus
$$
 p_N(\gamma)=a_\gamma
    \frac{\det(U_F+\Lambda_N)}{\det(U_G+\Lambda_N)},              \tag{P2}
$$
where $a_\gamma>0$ includes the interior elimination factors and is independent of $N$. Indeed the eliminated exterior factors cancel. $U_F,U_G$ are the interior response matrices on $B$, and $\Lambda_N$ is the exterior response, the same for the two graphs. The matrices $U$ need not be symmetric but are accretive: extending any real boundary vector by its interior solution, with value zero at $o$, gives $v^T U v$ equal to the energy of that extension. In particular $v^T U v>0$ for nonzero constant $v$, since the root component meets $B$. On the exterior, $v^T\Lambda_N v$ is the minimum undirected energy, with that boundary data. Throughout, an undirected edge has energy the squared difference, counted once.

Fix $L=\lfloor N/3\rfloor$, and retain only the exterior edges in the annulus between radii $R$ and $L$ (including along the outer but not along the inner boundary). Denote by $\Lambda_0$ its response with the outer boundary free and by $\Lambda_1$ the response when all values on the outer boundary are constrained to be one common, freely chosen constant. Then
$$
 \Lambda_0\le\Lambda_N,\Lambda_M\le\Lambda_1
$$
in quadratic form order: discard edges for the lower bound, or extend constantly for the upper. All four matrices are symmetric and have kernel the constants. We will prove the estimate
$$
 \operatorname{tr}\big(\Lambda_0^+(\Lambda_1-\Lambda_0)\big)
      \le C(R/L)^\alpha,                                        \tag{P3}
$$
with $+$ denoting the inverse on the orthogonal complement of constants and zero on constants.

To see that this suffices, write $A_t=U+\Lambda_0+tH$ for $U=U_F$ or $U_G$ and $H=\Lambda_N-\Lambda_0$ or $\Lambda_M-\Lambda_0$. For $0\le t\le1$, the symmetric part of $A_t$ is positive definite, so its determinant is positive. For $y$ perpendicular to constants, put $x=A_t^{-1}y$. Then
$$
 x^T\Lambda_0 x\le x^Ty
 \le (x^T\Lambda_0 x)^{1/2}(y^T\Lambda_0^+ y)^{1/2}.
$$
Consequently $0\le y^TA_t^{-1}y\le y^T\Lambda_0^+ y$. Decomposing $H$ as a sum of $yy^T$ yields
$$
 0\le \frac{d}{dt}\log\det A_t=\operatorname{tr}(A_t^{-1}H)
       \le \operatorname{tr}(\Lambda_0^+ H)\le C(R/L)^\alpha.
$$
This and (P2) give the uniform comparison.

## 2. Annular trace estimate

For boundary data $v$ write $h=h_v$ for its minimizing extension with the outer boundary free, and $\mathcal E_{\ge s}(h)$ for its energy on edges with both endpoints at norm at least $s$. Write $A_s$ for the square annulus of norms between $s$ and $2s$, and $\mathcal E_{A_s}$ for energy on edges in it. Whenever $R<s$ and $2s\le L$, modify $h$ to agree up to radius $s$ and be constant outside radius $2s$. Specifically interpolate linearly in radius between $h$ and the average $c$ of $h$ on $A_s$. The modified energy at radii at least $s$ is bounded by
$$
 C\bigg(\mathcal E_{A_s}(h)+s^{-2}\sum_{z\in A_s}|h(z)-c|^2\bigg)
 \le C'\mathcal E_{A_s}(h).                                     \tag{P4}
$$
The first bound follows by differencing the cutoff product. For the second, the square annulus is covered by four overlapping side rectangles of side lengths comparable to $s$, with successive overlaps of area comparable to $s^2$. In each rectangle the bound of the squared deviation sum from its mean by $C s^2$ times its energy follows by applying the interval bound along rows and then to the row means (the interval bound follows by telescoping and Cauchy–Schwarz). Differences of neighboring means squared are controlled by the two deviation sums divided by the overlap size, up to a factor two, proving the annular version.

By minimality for free data on the outer boundary this implies
$\mathcal E_{\ge s}(h)\le C'\mathcal E_{A_s}(h)$. Thus
$\mathcal E_{\ge 3s}\le(1-1/C')\mathcal E_{\ge s}$, increasing $C'$ above one. Iterating starting at $R+1$ gives, for some $\alpha>0$,
$$
 \mathcal E_{\ge s}(h)\le C (R/s)^\alpha\,v^T\Lambda_0 v
       \quad(R<s\le L).
$$

Now take $s=\lfloor L/4\rfloor$. For each edge $e$ in $A_s$ we have
$$
 |\nabla h(e)|^2
   \le C s^{-2}\mathcal E_{\ge\lfloor s/2\rfloor}(h)
   \le C s^{-2}(R/L)^\alpha v^T\Lambda_0 v.                       \tag{P5}
$$
Here $\nabla h(e)$ denotes the difference across the edge, with either orientation. For the first inequality, the parallel edge differences are harmonic in squares of radius up to $s/4$ around its initial vertex, since $h$ is harmonic there. For a walk started at the center of a square of radius $m$, the probability to first hit its boundary at any given point is at most $C/m$. Indeed, use independent continuous-time rate-one simple walks on the two axes. For a point on a vertical side, at the first time $\tau$ the horizontal walk hits either $\pm m$, the vertical walk has probability at most $C\mathbb E(1+\tau)^{-1/2}$ of being at the prescribed height, by the one-dimensional bound $\sup_j\Pr(X_t=j)\le C(1+t)^{-1/2}$ (Fourier inversion of $\exp(-t(1-\cos\theta))$). Since $\Pr(\tau\le t)\le t/m^2$ by the maximal inequality for the squared walk, summing over dyadic times below $m^2$ gives $C\mathbb E(1+\tau)^{-1/2}\le C'/m$. The other sides give the same estimate. Apply Jensen's inequality to harmonic averaging of the parallel differences, then average over integer radii $s/8\le m\le s/4$. Each translated edge is in at most one corresponding square boundary sum, proving (P5).

Let $v_j$ be an orthonormal basis of boundary data modulo constants for the $\Lambda_0$ inner product. Inequality (P5) bounds the squared norm of a linear functional; hence for each edge of $A_s$,
$$
 \sum_j |\nabla h_{v_j}(e)|^2\le C s^{-2}(R/L)^\alpha.
$$
By (P4), $v^T(\Lambda_1-\Lambda_0)v\le C'\mathcal E_{A_s}(h_v)$ since the modified function is constant at the outer boundary. Summing over the basis and the $O(s^2)$ edges proves (P3).

## 3. Passage to excursions

For any fixed finite lattice return trail $\gamma$, $p_N(\gamma)$ has a limit $p_\infty(\gamma)$ by the uniform comparison. These limits sum to at most one, by finite partial sums, without assuming tightness. For any $s_N=o(N)$ tending to infinity, compare with arbitrarily large $M$ using the inner radius $R=\lfloor s_N\rfloor+2$. Each torus excursion staying in the square lifts to a unique lattice trail there. Thus
$$
 \Pr_N(J_N\le r(\gamma)\le s_N)
 \le \exp\big(C(R/N)^\alpha\big)
       \sum_{r(\eta)\ge J_N} p_\infty(\eta)\ \longrightarrow\ 0
$$
for the uniformly chosen excursion, with the sum over finite lattice trails. Multiplying by four proves the first part of (P1); bounded or oscillating $s_N$ are covered by enlarging them to tend to infinity while remaining $o(N)$.

Finally $r(\gamma)\le|\gamma|$, and $|\gamma|\le4(2r(\gamma)+1)^2$ by counting departures. This implies the second part of (P1). In particular no limiting law for the logarithmic length ratio can put mass in any open subinterval with closure in $(0,1)$, proving the claimed gap.
