# Quantitative log-Minkowski stability at every fixed zonoid
Research draft for hostile review. New scope: quantitative stability at a fixed full-dimensional origin-symmetric zonoid versus an arbitrary origin-symmetric convex body (with sharp exponent at every fixed zonotope), with no shared reflections, regularity, or a priori shape bounds on the comparator. The underlying inequality and equality classification are prior.

## Statement
For convex bodies of dimension $d\ge2$ centered at the origin by symmetry, let $|K|$ denote volume, $h_K$ support function, $S_K$ surface-area measure, and $\bar V_K=h_K\,dS_K/(d|K|)$ normalized cone-volume measure. Set
\[
 A(K,L)=d\int\log(h_L/h_K)\,d\bar V_K-\log(|L|/|K|),\qquad
 \rho(L,H)=\|\log(h_L/h_H)\|_{L^\infty(S^{d-1})}.
\]
Fix a full-dimensional zonoid $K$. Write $K=\sum_{j=1}^s K_j$ in its finest decomposition into centered zonoids supported in complementary subspaces (described intrinsically below), and let $\mathcal E(K)=\{\sum_j c_j K_j:c_j>0\}$. There exist $C_K,\delta_K>0$ such that for every origin-symmetric convex body $L$ with $\delta=A(K,L)\le\delta_K$,
\[
 \inf_{H\in\mathcal E(K)}\rho(L,H)\le C_K\delta^{1/d}.
 \tag{1}
\]
The exponent $1/d$ cannot be increased for **any fixed zonotope** $K$, even with $L$ restricted to symmetric polytopes. We make no per-reference exponent-optimality assertion for nonpolytopal $K$. Neither (1) nor its sharpness imposes any extra symmetry on $L$. The metric uses the fixed ambient coordinates: no unrelated affine equivalence is allowed.

## 1. Determinant deficit decomposition
This section works for any full-dimensional reference zonoid $K$. Its even generating measure $\mu_K$ on the unit sphere is normalized by $h_K(w)=\int|w\cdot v|\,\mu_K(dv)$. Let $\mathbf P_K$ be the law of an ordered $d$-tuple with density $[2^d/(d!\,|K|)]|\det(v_1,\ldots,v_d)|$ relative to $\mu_K^{\otimes d}$. This is normalized by the zonotope volume expansion, extended by approximation. Write $K_u=P_{u^\perp}K$ and $L_u=P_{u^\perp}L$, with volumes in dimension $d-1$, and $h_{\Pi K}(u)=|K_u|$ for unit $u$. Its first marginal is
\[
 q_K(du)=\frac{2|K_u|}{d|K|}\,\mu_K(du).
 \tag{2}
\]
Indeed, in $\det(u,v_2,\ldots,v_d)$ project the last $d-1$ vectors to $u^\perp$; the projections have direction measure given by the pushforward of $|P_{u^\perp}v|\,\mu_K(dv)$ on their normalized directions (discard zero projections). The projected determinant formula gives (2) and also shows that conditional on $v_1=u$ the projected directions of $v_2,\ldots,v_d$ have law $\mathbf P_{K_u}$.

The uniform signed choice of a unit normal to $v_2,\ldots,v_d$ has law $\bar V_K$. First, for an atomic generating measure, group the independent $(d-1)$-tuples by their span: their total $(d-1)$-determinant weight is $(d-1)!/2^{d-1}$ times the area of one of the opposing facets with that span. The facet is a translate of the zonotope of generators in the span. Integrating out $v_1$ multiplies the weight by $h_K(n)$, and choosing both signs with probability $1/2$ gives $h_K(n)\,S_K(\{n\})/(d|K|)$ at each unit facet normal $n$. For general generating measures use weak approximation by even finite measures, convergence of support functions uniformly and of surface-area measures weakly. For a continuous normal test function, its sign-averaged value times the determinant extends continuously by zero at degeneracy, which makes the probability limit rigorous. The same normal-law argument holds in dimension one with an empty tuple and the uniform two signs.

Conditional on $v_1=u$, the uniform signed normal to $u,v_3,\ldots,v_d$ is the signed normal to the projected $v_3,\ldots,v_d$ inside $u^\perp$; hence its conditional distribution is $\bar V_{K_u}$. Exchangeability shows that after averaging in $u$ its distribution is $\bar V_K$. In particular, as projection just restricts support functions,
\[
 \int\int\log(h_{L_u}/h_{K_u})\,d\bar V_{K_u}\,dq_K(u)
 =\int \log(h_L/h_K)\,d\bar V_K.
 \tag{3}
\]

Define $R(u)=|L_u|/|K_u|$, $f(u)=(|L|/|K|)/R(u)$, and define the zonoid $J$ by $d\mu_J=f\,d\mu_K$. The function $f$ is positive, continuous and even, so $J$ is full dimensional. Cauchy's projection formula and (2) give
\[
 V(L[d-1],J)=\frac{1}{d}\int h_J\,dS_L
 =\frac{2}{d}\int f(u)|L_u|\,\mu_K(du)=|L|.
 \tag{4}
\]
Minkowski's first inequality gives $|J|\le |L|$. The probability likelihood ratio is $d\mathbf P_J/d\mathbf P_K=(|K|/|J|)\prod_i f(v_i)$, so
\[
 D(\mathbf P_K\|\mathbf P_J)
 =\log(|J|/|K|)-d\int\log f\,dq_K.
\]
Combining with (3) yields the exact identity
\[
 (d-1)A(K,L)=d\int A(K_u,L_u)\,dq_K(u)
       +\log(|L|/|J|)+D(\mathbf P_K\|\mathbf P_J).
 \tag{5}
\]
Specifically, the integral on the right multiplied by $d$ is $d(d-1)\int\log(h_L/h_K)\,d\bar V_K-d\int\log R\,dq_K$, while the last two terms sum to $-(d-1)\log(|L|/|K|)+d\int\log R\,dq_K$. No generating measure for $L$ is used. In dimension one the deficit is zero for centered intervals. Induction therefore makes every term of (5) nonnegative; the nonnegativity theorem itself is known.

## 2. A continuous generator support needs only finitely many determinant rectangles
In this section write $\mu=\mu_K$ and let $S=\operatorname{supp}\mu\subset S^{d-1}$. Choose a basis $b_1,\ldots,b_d$ from $S$, write $\ell_j(v)$ for the coordinates in this basis, and put an edge $ij$ in the index graph if some $v\in S$ has $\ell_i(v)\ell_j(v)\ne0$. Let $C$ range over the connected components, and set $E_C=\operatorname{span}\{b_i:i\in C\}$, $S_C=S\cap E_C$. The direction support is partitioned into $S_C$: all nonzero coordinates of any one generator lie in its component. The measure on $S_C$ generates a body $K_C$ with relative interior in $E_C$ (all the $b_i$ for $i\in C$ are support points of this restriction, as the finitely many compact $S_C$ are disjoint). The complementary sum of the $K_C$ is $K$.

This component decomposition is finest: in any complementary decomposition supporting the generators, each basis vector belongs to one component space and the basis subsets must span those spaces. Any two nonzero coordinates of the same generator must then belong to the same component. Equivalently this is the finest body decomposition into direct summands, since the complementary projections of a zonoid are zonoids, and the sum of their even generating measures is the unique even generating measure of $K$. For completeness, if $L=H=\sum c_CK_C$, every independent generator tuple contains $\dim E_C$ directions in each block. The normal to its last $d-1$ directions annihilates all but the first direction's block, whose probability is $\dim E_C/d$ by exchangeability. Thus the cone-volume average of $\log(h_H/h_K)$ is $\sum_C(\dim E_C/d)\log c_C$, and $\log(|H|/|K|)=\sum_C\dim E_C\log c_C$. These dilates have zero deficit, and (1) at $\delta=0$ below shows conversely that these are all equality bodies.

Choose a fixed $\epsilon>0$ small enough that the closed sets
\[
 R_j=\{v\in S:|\ell_j(v)|\ge\epsilon\}
\]
cover $S$, and such that $\mu(R_i\cap R_j)>0$ for every edge of the index graph. The covering is possible since $\max_j|\ell_j(v)|\ge 1/d$ on the unit sphere (all $b_i$ are unit). For each of the finitely many edges choose one witness $v\in S$ and take $2\epsilon$ less than both absolute coordinates. Its relatively open neighborhood in the sphere then has positive $\mu$-measure and sits, after restricting to $S$, in $R_i\cap R_j$. Also $\mu(R_j)>0$ from a neighborhood of $b_j$.

For each $i$ choose a small fixed relatively open neighborhood $U_i$ of $b_i$ in $S$, of positive $\mu$-measure. The choices can be so small that, for every $j$, the determinant of an ordered tuple with position $j$ in $R_j$ and positions $i\ne j$ in $U_i$ has absolute value $\ge m_K>0$. Indeed at the exact basis values except for $v$ at $j$, its absolute determinant equals $|\det(b_1,\ldots,b_d)|\,|\ell_j(v)|$; continuity is uniform for $v$ on the compact sphere and there are only finitely many $j$.

Let $a=|K|/|J|$ and $Q=d\mathbf P_J/d\mathbf P_K=a\prod f(v_i)$. Using $-\log t\ge 2(1-\sqrt t)$ and $\int Q\,d\mathbf P_K=1$ gives
\[
 \int(\sqrt Q-1)^2\,d\mathbf P_K\le D(\mathbf P_K\|\mathbf P_J)\le (d-1)\delta.
 \tag{6}
\]
On each of the determinant rectangles just described, the density of $\mathbf P_K$ is bounded below by a positive constant depending only on $K$. Fubini, dividing by the positive product mass of the $d-1$ fixed neighborhoods, allows us to choose one tuple of values at positions other than $j$ for which
\[
 \int_{R_j}\big(\sqrt{f(v)/c_j}-1\big)^2\,\mu(dv)\le C_K\delta,
 \qquad
 c_j=\left(a\prod_{i\ne j}f(v_i)\right)^{-1}>0.
 \tag{7}
\]
The chosen tuple and $c_j$ may depend on $L$, with no required bounds on either. Cauchy-Schwarz, by factoring $|f/c_j-1|=|\sqrt{f/c_j}-1|(\sqrt{f/c_j}+1)$ and using the triangle inequality in $L^2(\mu|_{R_j})$ for the second factor, gives
\[
 \int_{R_j}|f(v)/c_j-1|\,\mu(dv)\le C'_K\sqrt\delta
 \tag{8}
\]
for $\delta\le1$.

For an edge $ij$, put $m_{ij}=\mu(R_i\cap R_j)>0$ and $F_{ij}=\int_{R_i\cap R_j}f\,d\mu$. Both $F_{ij}/c_i$ and $F_{ij}/c_j$ differ from $m_{ij}$ by at most $C'_K\sqrt\delta$ by (8). For small enough $\delta$ they are positive and $\log(c_i/c_j)=O_K(\sqrt\delta)$, by the finite positive minimum of the $m_{ij}$, ignoring this bound when the graph has no edges. Choose one representative value $c_C$ in each component and use paths of length at most $d-1$. Then $c_j/c_C=1+O_K(\sqrt\delta)$ for $j\in C$. The sets $R_j$ with $j\in C$ cover $S_C$ and do not meet the other components. Applying (8) on these finitely many sets and using $|f/c_C-1|\le(c_j/c_C)|f/c_j-1|+|c_j/c_C-1|$ gives
\[
 \int_{S_C}|f(v)/c_C-1|\,\mu(dv)\le C''_K\sqrt\delta.
 \tag{9}
\]

Let $J_C$ be generated by $f\,\mu|_{S_C}$. Inequality (9) yields, for **every** ambient direction $w$,
\[
 |h_{J_C}(w)-c_Ch_{K_C}(w)|\le C''_K c_C\sqrt\delta\,|P_{E_C}w|.
\]
The projection here is orthogonal onto the individual space $E_C$; the various $E_C$ need not be orthogonal. Since $K_C$ contains a relative ball of radius $r_C>0$, $h_{K_C}(w)\ge r_C|P_{E_C}w|$, including when the latter vanishes. Thus each term is controlled *relatively* by $O_K(\sqrt\delta)c_Ch_{K_C}(w)$. Sum over $C$, use positivity of centered support functions, and choose $\delta_K$ small so the relative error is below $1/2$. For $H=\sum c_CK_C$ we obtain
\[
 \rho(J,H)\le C_K\sqrt\delta.
 \tag{10}
\]
In particular no inner or outer radius requirement on $L$, and no uniform absolute bound on the block scales, is used.

## 3. From near Minkowski equality to support distance, both ways
Put $\theta=\log(|L|/|J|)\in[0,(d-1)\delta]$ and $J'=e^{\theta/d}J$. Scale both $J'$ and $L$ by $|L|^{-1/d}$, writing them as $B$ and $A$ respectively, of volume one. By (4), $V(A[d-1],B)=e^{\theta/d}$. For $s_i=V(A[d-i],B[i])$, Alexandrov-Fenchel gives $s_i^2\ge s_{i-1}s_{i+1}$. Since $s_0=1$, the successive ratios are nonincreasing, so the **reverse** mixed volume satisfies $1\le V(B[d-1],A)=s_{d-1}\le s_1^{d-1}=e^{(d-1)\theta/d}$; its lower bound is Minkowski.

For volume-one bodies the Diskant inequality for the relative inradius of $B$ in $A$, allowing translation, reads
\[
 r(A,B)\ \ge\ M^{1/(d-1)}-\big(M^{d/(d-1)}-1\big)^{1/d},
 \quad M=V(A[d-1],B).
\]
Use it in each order with the two bounds above. For sufficiently small $\theta$ both relative inradii are $\ge1-C_d\theta^{1/d}$. For centered symmetric bodies a translated inclusion of a positive homothet implies the centered inclusion of the same homothet, by averaging it with its reflection in the origin. The resulting two centered inclusions give $\rho(A,B)\le C'_d\theta^{1/d}$. Since $\rho(J',J)=\theta/d$, we have $\rho(L,J)\le C''_d\theta^{1/d}$. Combine (10) with $\delta^{1/2}\le\delta^{1/d}$ for $d\ge2$, $\delta\le1$, to prove (1).

## 4. Every reference zonotope has matching sharp examples
Take a vertex $v$ of $K$ and a unit vector $u$ in the interior of its normal cone, so $u$ exposes $v$ alone. For small $\epsilon>0$ set $L_\epsilon=K\cap\{x:|u\cdot x|\le h_K(u)-\epsilon\}$. Each of the two removed caps is, up to translation and a dilation by $\epsilon$, a fixed bounded full-dimensional cap of the tangent cone: all nonincident constraints are slack near $v$, and $u$ is strictly negative on each nonzero direction of the tangent cone displaced to $0$. Thus $|K|-|L_\epsilon|=c(K,u)\epsilon^d$ for small $\epsilon$, with $c(K,u)>0$. Every original facet has some relative-interior point strictly between the two exposed support planes, so its support value is unchanged by both cuts for all sufficiently small $\epsilon$. In particular
\[
 A(K,L_\epsilon)=-\log(|L_\epsilon|/|K|)\asymp_{K,u}\epsilon^d.
\]
For each block $K_j$, choose an original facet normal of $K$ annihilating the other blocks: pull back the functional of any facet of the $E_j$-body $K_j$ across the direct sum. This exposes a product of that facet and the entirety of all other blocks, of dimension $d-1$. If $H=\sum c_jK_j$ and $\rho(L_\epsilon,H)=\eta$, evaluating at these normals gives $|\log c_j|\le\eta$ for every $j$ because the facet supports were unchanged. Consequently $e^{-\eta}h_K\le h_H\le e^\eta h_K$ in all directions. In direction $u$, $h_{L_\epsilon}(u)=h_K(u)-\epsilon$ (the section at that height is nonempty). The triangle inequality in that direction gives $2\eta\ge-\log(1-\epsilon/h_K(u))\ge\epsilon/h_K(u)$. This is a lower bound against the **entire** equality family, not just against $K$ itself, and proves exponent optimality.

## Priority and scope
- [Böröczky–Lutwak–Yang–Zhang, The log-Brunn-Minkowski inequality (2012)](https://math.nyu.edu/~yangd/papers/LBMI.pdf) poses the conjectural log-Minkowski inequality and direct-summand equality and proves the planar case.
- [van Handel, The local logarithmic Brunn-Minkowski inequality for zonoids, Corollary 1.6](https://web.math.princeton.edu/~rvan/logzon221121.pdf#page=4) already proves the log-Minkowski inequality for symmetric $K,L$ with $K$ a zonoid. [Xi, The Reverse-log-Brunn-Minkowski inequality, Theorem 4.4](https://arxiv.org/html/2307.04266v4#Thmtheorem4.4) already proves the full direct-summand equality classification for this setting. Equation (5) is a quantitative route used here, not a second result or a new inequality/equality solution. No claim concerns the full log-Brunn-Minkowski conjecture.
- [Böröczky–De, Stability of the log-Brunn–Minkowski inequality in the case of many hyperplane symmetries](https://arxiv.org/abs/2101.03395), and [De, Chapter 4](https://www.etd.ceu.edu/2023/de_apratim.pdf#page=81), give quantitative results for two bodies with $d$ shared independent hyperplane reflection symmetries. The fixed-reference arbitrary-comparator statement and its sharp exponent are not consequences of that hypothesis. Böröczky–De (p. 6 of the linked preprint) already use cube vertex chops to produce a 1/d obstruction for a different cone-volume-distance stability statement; the sharpness here is for the logarithmic deficit and every reference zonotope. [Wang's recent monotonicity result](https://arxiv.org/abs/2510.19061) concerns the local log-Brunn-Minkowski deficit, not this global two-body stability statement. Targeted searches did not locate the fixed-zonoid stability result above; priority remains subject to independent review.
- For the relative inradius inequality see [Diskant's primary treatment](https://www.mathnet.ru/links/d7f171bc1136d700043eb4fda82309cc/jmag596.pdf), or the formula as recorded in [Lehmann–Xiao](https://epiga.episciences.org/3779/pdf#page=13). This is an ordinary mixed-volume input, distinct from the logarithmic deficit.
