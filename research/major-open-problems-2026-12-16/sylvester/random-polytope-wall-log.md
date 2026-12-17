# The complete logarithmic polynomial and the facet remainder for polytopal boundary sampling

Use [*Random samples on the boundary of a polytope: flag laws and two limiting regimes*](random-polytope-wall-fluctuations.md) and [*The surface-area coordinate in the polytopal boundary flag law*](random-polytope-wall-surface.md), called the flag theorem and surface supplement below. Let $d\ge3$ and $K$ be **any** full-dimensional convex polytope. Keep the hypotheses of the flag theorem and assume additionally that on each wall the surface density is polynomial on each cell of a finite polytopal subdivision. In particular it can be constant wall by wall. Use a fixed sample of $n$ points or a Poisson sample of mean $n$. Write
$$
 W_n=\big(\mathbf f,\ n\Delta V_{d-1},\ n^{d/(d-1)}\Delta V_d\big),
 \qquad \Delta V_i=V_i(K)-V_i(Q_n),\qquad L=\log n.
$$

**Theorem.** For any fixed nonempty list of coordinates of $W_n$ (repetitions allowed) the corresponding joint cumulant $C(n)$ satisfies
$$
 C(n)=P(L)+O(n^{-\eta}),
 \tag{1}
$$
where $P$ is a real polynomial of degree at most $d-2$, **the same in both sampling models**, and $\eta>0$. If the list includes the last coordinate, $P$ is constant. The conclusion also holds, with the natural product degree bound, for raw moments. In particular all means and covariances of the first $d+1$ coordinates have the leading coefficients in the flag theorem and surface supplement with additive error $O((\log n)^{d-3})$.

For an expectation $A(n)=\mathbb E f_j(Q_n)$ let $Q$ denote its polynomial from (1), with leading term $c(\log n)^{d-2}$, $c>0$. For every fixed $q\ge1$ and the forward difference operator $\Delta$ in $n$,
$$
 n^q\Delta^q A(n)
 =\left.\prod_{j'=0}^{q-1}(\partial_L-j')Q(L)\right|_{L=\log n}
       + O(n^{-\eta_q})
 \ \sim\ (-1)^{q-1}(q-1)!(d-2)c(\log n)^{d-3}.
 \tag{2}
$$
In particular all expected face numbers are eventually strictly increasing. This is not a threshold uniform in $q$ or an all-sample-size assertion.

**The Reitzner–Schütt–Werner facet formula.** In the uniform law, let $c_d$ denote the constant multiplying the number of vertices of a simple polytope in [Theorem 1.1 of Reitzner–Schütt–Werner](https://arxiv.org/pdf/1911.05917#page=3). A simple polytope has $d!$ complete flags per vertex, so the leading coefficient in the flag theorem is $c_d/d!$ per flag by comparison on any simple polytope. Thus for **all** $K$ in this theorem
$$
 \mathbb E f_{d-1}(Q_n)
 =\frac{c_d}{d!}F(K)(\log n)^{d-2}
       \big(1+O(1/\log n)\big)
 \tag{3}
$$
in the uniform case. This gives the extension conjectured immediately after their Theorem 1.1, including the displayed order of remainder. In the sentence there translating vertex count into flag count the needed hypothesis is **simple**, as in their theorem, not simplicial.

## 1. Bounds before expansion

The flag theorem and surface supplement bound each fixed Poisson cumulant of the first $d+1$ coordinates by $O(M)$, $M=L^{d-2}$, via (6)–(10) of the flag theorem. To see the sharper bound for cumulants containing the last coordinate, set $Y_n=n^{d/(d-1)}\Delta V_d$ and allocate it to mixed facets using the same origin and support cutoff as in (1) of the surface supplement. The weight of an oriented mixed tuple $F$ passing the cutoff is
$$
 n^{d/(d-1)}
 \big[\operatorname{Vol}_d(K\cap \operatorname{cone}_o F)
           -\operatorname{Vol}_d(\operatorname{conv}(o,F))\big],
 \tag{4}
$$
where $\operatorname{cone}_o F$ consists of rays from $o$ through $F$. All other weights are zero. On the good event the facet cones partition up to null sets; old wall facets have no deficit. The exceptional errors are exponentially small in each fixed moment, as before.

Write $m=\max(t_{d-1},t_d)$, $T=\sum t_l-m$ and $y=ne^{-T}$ as in the flag theorem. For $x\in F$ the radial multiplier $\lambda(x)$ to $\partial K$ satisfies $\lambda(x)-1\le C e^{-m}$. Indeed the coordinate for a terminal wall with label $m$ is $O(e^{-m})$ on the whole simplex; when $m$ is large, the radial ray must reach that wall plane within this additional factor, as the origin has a strictly positive coordinate there. For bounded $m$ use the uniform cutoff bound for $\lambda$. Since $|F|_{d-1}\le C e^{-T}$, integrating radially (the factor at $x$ is $h_F(\lambda(x)^d-1)/d$ in the notation of the surface supplement) bounds (4) by
$$
 C n^{d/(d-1)} e^{-T-m}
    =C y^{d/(d-1)} e^{-h},\qquad h=m-T/(d-1)\ge -D_0 .
 \tag{5}
$$
Thus the moment and resampling estimates (6), (10) of the flag theorem still apply with a further factor $e^{-h}$ for each occurrence of a $Y_n$ score in a cumulant. Formally, first multiply that score by $e^h$: this costs at most an extra power of $y$ on the unweighted count, absorbed in (6). Then use multilinearity. When a $Y_n$ label is present, integrate relative to it, giving $O(1)$ in place of $O(M)$: for $\epsilon,c>0$,
$$
 \int_{\mathcal T}y^\epsilon e^{-c(y+a)}e^{-h}\,dt=O(1).
$$
This is the continuous version of (22) in the flag theorem. At fixed $T$, each entry after deleting one larger terminal label is within $C(1+h_+)$ of $T/(d-1)$ by near ordering. At fixed $h,T$ the remaining $d-2$ free coordinates therefore occupy at most $C(1+h_+)^{d-2}$ volume, and the change to these variables and $h,T$ is linear with constant Jacobian on either terminal ordering. Now integrate $h$ and $T$.

The fixed-sample likelihood comparison (19) of the flag theorem applies unchanged by (5), even dropping $e^{-h}$ up to a constant. Hence the two models' raw joint moments and joint cumulants of each fixed order $r$ differ by $O_r(M^r/n)$: use the finite moment-partition formula for cumulants and the bounds $O_j(M^j)$ on the raw moments of order $j$. This gives the required growth bounds and will ensure identical logarithmic polynomials.

## 2. A finite-dimensional integral representation

For every fixed raw joint moment, up to an exponentially small error, there is a finite linear combination of terms
$$
 n^\gamma (n)_p \int_{\mathcal D} g(z)(1-w(z))^{n-p}\,dz
 \quad\text{or}\quad
 n^{\gamma+p}\int_{\mathcal D} g(z)e^{-n w(z)}\,dz ,
 \tag{6}
$$
respectively for fixed size and Poisson sampling, where $(n)_p$ is the falling factorial. Here $\gamma\ge0$ is rational, $p$ is a fixed nonnegative integer, $\mathcal D$ bounded semialgebraic, $g$ bounded semialgebraic and $0\le w\le1$ semialgebraic. In this representation one uses the **original oriented tuples**, not the log labels or the frame decomposition.

Indeed expand the product of finite tuple sums from the flag theorem §1, the surface supplement (1) and (4) here, with their deterministic additions. Enumerate the finitely many overlap patterns of the anchor indices, leaving $p$ distinct anchors. Use ordered anchors, dividing by the tuple permutation counts as needed. Sum over walls for each anchor in fixed affine wall coordinates and over the finitely many orientations. Test that the listed anchors themselves do not violate any open-cap emptiness constraint of any tuple; for a wall subfacet test only anchors on that wall. Coinciding anchors across different tuples are thereby handled as well. Conditional on the listed anchors, all others must miss the union of the open caps in their respective walls; $w$ is its $\mu$-mass. The ordered factorial formulas give precisely the factors in (6). The power $n^\gamma$ collects the explicit normalizations, independent of the anchor pattern.

For detail on semialgebraicity:

* Hyperplane, sidedness, cutoff and rank tests use polynomial signs and radicals. For the fan weights take the testing directions uniform on the respective Euclidean unit balls instead of Gaussian (only signs are used), adding independent such variables for the factors of a product. Inverses on nonsingular matrices and the subset tests are semialgebraic. Fixed-dimensional factors from these probability normalizations are constant.
* On every wall the union mass can be computed by inclusion-exclusion and integrating the polynomial density over clipped polytopes. An open inequality identical to equality on a wall gives an empty constraint region there when testing that open cap; handle this case first. Other strict boundaries in the wall are null. In fixed dimension and with finitely many inequalities, possible vertices come from nonsingular active systems, with feasibility tested by signs. Full-dimensional pieces can be triangulated on a finite semialgebraic partition, for example by a fixed pulling order with the incidence data read from the inequalities. Integrals of a polynomial over the resulting simplices are semialgebraic by affine substitution and fixed monomial moments on a reference simplex.
* In the surface weight the radial image has area given by the sum of the areas of each wall clipped by $\operatorname{cone}_o F$. This cone is described by nonnegative coefficients in an invertible shifted anchor matrix, owing to the strict support cutoff. The same clipping computes (4) in dimension $d$. Areas of simplices use Gram determinants. All quantities after extracting the powers of $n$ are bounded, by the cutoff or compactness.

This proves (6), including signed weights and overlapping caps. The union of caps here is taken in **surface** measure and includes both mixed and single-wall tests.

## 3. Expansion, cancellation and differences

For the Poisson formula use $s=w$. For the fixed-size formula discard $w>1/2$ at exponentially small cost and use $s=-\log(1-w)$, absorbing $(1-w)^{-p}$ into the weight. This new phase is globally subanalytic since the logarithm is restricted to $[1/2,1]$. After expanding the falling factorial, consider a single integral times a rational power of $n$. With the adjusted weight write
$$
 H(t)=\int_{\mathcal D} g(z)\mathbf1_{\{s(z)\le t\}}\,dz,\qquad
 I(n)=\int_{\mathcal D}g(z)e^{-n s(z)}\,dz
     = n\int_0^\infty e^{-nt}H(t)\,dt .
$$
The last equality follows from Fubini even for a mass at zero. By [Cluckers–Miller, Theorem 1.3](https://arxiv.org/pdf/0911.4373#page=3), $H$ is constructible, a finite sum of products of globally subanalytic functions and logarithms of positive such functions. By the one-variable Puiseux lemma (e.g. [Valette, Proposition 1.8.4](https://arxiv.org/pdf/2507.23622#page=38)), every globally subanalytic factor has a convergent Laurent series in a root of $t$ near $0^+$. In logarithmic arguments extract a power of $t$ and a positive analytic unit; its logarithm is then a multiple of $\log t$ plus an analytic function of a root. Thus $H$ has a convergent Puiseux-log expansion with a common denominator of powers and bounded log degree. Since $H$ is bounded, negative powers and nonconstant logs at exponent zero cancel after like powers are collected.

Truncate at an arbitrarily high exponent. Substitute $u=nt$ in $I(n)$ and integrate each $t^\alpha(\log t)^j$ by the finite moments of $u^\alpha e^{-u}(\log u)^l$, $\alpha\ge0$, $0\le l\le j$. The tail away from zero is exponentially small, and a remainder $O(t^B(1+|\log t|)^J)$ gives $O(n^{-B}(1+\log n)^J)$. Therefore each joint raw moment, and hence each joint cumulant by finite products and sums, has an expansion to any prescribed algebraic precision in rational powers of $n$ times polynomials in $L$, with powers discrete and bounded above. In particular a remainder $O(n^{-A})$ is available for any fixed $A$ after enough terms, allowing for all prefactors and products.

Now use §1. Positive powers must vanish, and the polynomial at power zero has degree at most $d-2$ for cumulants and is constant if a $Y_n$ coordinate occurs. The two models have identical polynomials at power zero because their differences are $o(1)$. This proves (1), and the same argument gives the raw moment statement by multiplying cumulant expansions.

To justify (2), truncate the expansion with error $O(n^{-q-2})$ **before** applying the $q$th difference. For each differentiable power-log term use
$$
 \Delta^q f(n)=\int_{[0,1]^q}f^{(q)}(n+t_1+\cdots+t_q)\,dt.
$$
After multiplication by $n^q$ the negative powers remain power-saving, and for $Q(\log n)$ one gets exactly the displayed operator up to $O(n^{-1}(1+L)^{d-2})$. Its leading term for $q\ge1$ has coefficient $(-1)^{q-1}(q-1)!(d-2)c$. This proves (2) and completes the argument. $\square$
