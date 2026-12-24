# Sharp volume product for real subspaces of $L_p$, $1<p<2$

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r192.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## Statement

[Problem 12 of the 2010 AIM workshop *Mahler's conjecture and duality in convex geometry*, p. 2](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=2) asks whether the volume product of the unit ball of an $n$-dimensional space embedded in $L_p$ is at least that of the $\ell_p^n$ ball for $1<p<2$. We use real spaces and linear isometric embeddings. The ambient $L_p$ space need not be finite-dimensional.

Write $|K|$ for Lebesgue volume, $\|\cdot\|_K$ for the norm with unit ball $K$, and
$$
K^\circ=\{y\in\mathbb R^n:\langle x,y\rangle\le1\ \text{for all }x\in K\}.
$$
The product $\mathcal P(K)=|K|\,|K^\circ|$ is unchanged by invertible linear maps. Let $B_p^n$ be the unit ball of $\ell_p^n$.

**Theorem.** Let $n\ge1$, $1<p<2$, $q=p/(p-1)$, and let $K$ be the unit ball of an $n$-dimensional subspace of $L_p$ in linear coordinates. Then
$$
\boxed{\quad |K|\,|K^\circ|\ \ge\ |B_p^n|\,|B_q^n| .\quad}
$$
Equality holds precisely for invertible linear images of $B_p^n$.

The proof represents the two volumes for finite sums of $p$-th powers by opposite half-moments of a random determinant. For two independent stable matrices the key step is to color a common Poisson process, changing the coloring probability as each slot of a mixed discriminant is treated. This gives the sharp constant without assuming independence of the eigenvalues. Approximation and a one-sided limit complete the argument for arbitrary subspaces.

## Prior work and what is new

The target is the sharp $p$-dependent constant for this class of subspaces. It is not the general symmetric Mahler bound $4^n/n!$ or the preceding AIM question for $p<1$. [Karasev, Theorem 4.2](https://arxiv.org/pdf/1902.08971#page=9) proves the Mahler bound for hyperplane sections and projections of $\ell_p$ balls.

Write $Z_p=K^\circ$, so its support function is $\|x\|_K=(\int |\langle x,u\rangle|^p\,d\sigma(u))^{1/p}$ for a measure $\sigma$ as in Section 5. For even isotropic $\sigma$, [Lutwak, Yang and Zhang, Theorems 1–2](https://math.nyu.edu/~yangd/papers/lp_subspaces.pdf#page=5) give, in particular, the sharp Ball–Barthe inequalities $|Z_p^\circ|\le|B_p^n|$ and $|Z_p|\ge|B_q^n|$. The factors are bounded in opposite directions. For finite generators [Campi and Gronchi, Theorems 4.3–4.4](https://www3.diism.unisi.it/~campi/files/lavori/Schneiderdef2.pdf#page=3) minimize $|Z_1|/|Z_p|$ and $|Z_p^\circ|\,|Z_1|$, where $Z_1$ uses the same generating segments. The product here is the quotient of their two functionals, not either one. The proposed comparison below controls the product directly and identifies all equality cases. See the [literature assessment](../../../review/reports/r192.md#5-prior-work) for nearby results.

## 1. Stable matrices

Put $\alpha=p/2\in(1/2,1)$. First allow any $0<\alpha<1$. Let $\sigma$ be a finite positive measure on $S^{n-1}$ whose support spans $\mathbb R^n$. Use a Poisson point process $(t_i,u_i)$ on $(0,\infty)\times S^{n-1}$ of intensity
$$
\frac{\alpha}{\Gamma(1-\alpha)}\,t^{-1-\alpha}\,dt\,d\sigma(u)
$$
and set
$$
S=\sum_i t_i u_i u_i^t .
$$
The sum is finite in trace almost surely: small jumps have finite expected sum and there are only finitely many large ones. The sampled directions are almost surely dense in $\operatorname{supp}\sigma$, as each open set of positive measure has infinitely many small jumps, using a countable base. Thus $S$ is positive definite. For the Poisson Laplace formula, mapping and independent marking used below, see [Last and Penrose, *Lectures on the Poisson Process*, Theorems 3.9, 5.1 and 5.8](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=35). The Laplace formula gives
$$
\mathbb E e^{-x^t Sx}=\exp\left(-\int|u\cdot x|^{2\alpha}\,d\sigma(u)\right).
\tag{1}
$$
Indeed integration by parts gives $\frac{\alpha}{\Gamma(1-\alpha)}\int_0^\infty(1-e^{-bt})t^{-1-\alpha}\,dt=b^\alpha$.

Let $T$ be an independent copy. For any $r>0$ the matrix $S+rT$ comes from the union of the first cloud and the second with jump sizes multiplied by $r$. Their intensities are in the ratio $1:r^\alpha$. Equivalently, given the uncolored union, the labels identifying the first cloud are independent Bernoulli variables of parameter
$$
\pi_r=(1+r^\alpha)^{-1}.
\tag{2}
$$
This is the Poisson splitting property: starting with the sum intensity and independently assigning these labels gives two independent Poisson processes of the required intensities, as can be checked on disjoint finite-intensity sets by their probability generating functions.

## 2. A mixed discriminant inequality

Let $D(A_1,\ldots,A_n)$ denote the symmetric multilinear polarization of determinant, normalized by $D(A,\ldots,A)=\det A$. It is invariant under simultaneous orthogonal conjugation and is nonnegative on positive semidefinite inputs. Indeed expand each input into positive rank-one terms and use
$$
D(v_1v_1^t,\ldots,v_nv_n^t)=\frac{1}{n!}\det[v_1,\ldots,v_n]^2 .
$$
Thus it is increasing in each slot in the positive semidefinite order when all inputs are positive semidefinite.

For $0\le x\le1$ let
$$
g_r(x)=\frac{x}{x+r(1-x)},\qquad
B_r=(S+rT)^{-1/2}S(S+rT)^{-1/2},\qquad B=B_1 .
$$
Each $g_r$ is operator monotone on $[0,I]$. For $r\ne1$, use
$$
g_r(X)=\frac1{1-r}\left(I-r(rI+(1-r)X)^{-1}\right)
$$
and order reversal under inversion; $g_1(X)=X$.

**Lemma.** For $0\le k\le n$ and $r_1,\ldots,r_k>0$,
$$
\mathbb E D(g_{r_1}(B),\ldots,g_{r_k}(B),I^{[n-k]})
\ \ge\ \prod_{j=1}^k\pi_{r_j},
\tag{3}
$$
where the notation $I^{[l]}$ means $l$ identity slots. If $k\ge2$ and some two parameters are unequal, inequality is strict unless $\operatorname{supp}\sigma$ is contained in the union of $n$ lines through the origin.

*Proof.* The following change of coordinates is simultaneous, which is essential because separate conjugations need not preserve a mixed discriminant. Fix an anchor $r>0$ and put
$$
C=B+r(I-B),\qquad O=(S+rT)^{-1/2}(S+T)^{1/2} C^{1/2}.
$$
Since $(S+T)^{1/2}C(S+T)^{1/2}=S+rT$, the matrix $O$ is orthogonal. Direct substitution yields
$$
B_r=O g_r(B)O^t,\qquad
g_{s/r}(B_r)=O g_s(B) O^t\quad (s>0)
\tag{4}
$$
by $g_a\circ g_b=g_{ab}$. In particular the first input in (3) becomes $B_r$ when $r=r_1$, every other input becomes $g_{r_j/r}(B_r)$ and identity inputs are unchanged.

Condition on the uncolored union at this anchor. With $A=S+rT$ and $(t_i,u_i)$ now denoting the points of the union, set $v_i=\sqrt{t_i} A^{-1/2}u_i$, $V_i=v_i v_i^t$. By (2),
$$
\sum_i V_i=I,\qquad B_r=\sum_i\eta_i V_i,\qquad
\eta_i\ \text{independent Bernoulli}(\pi_r).
$$
For each $i$ define
$$
H_i(X)=D(V_i,g_{r_2/r}(X),\ldots,g_{r_k/r}(X),I^{[n-k]}).
$$
This is increasing on $0\le X\le I$ by the two monotonicity properties. Keeping all labels except $\eta_i$ fixed and writing $X_i=\sum_{j\ne i}\eta_j V_j$, we obtain
$$
\mathbb E_{\eta_i}\big[(\eta_i-\pi_r)H_i(B_r)\big]
=\pi_r(1-\pi_r)\big[H_i(X_i+V_i)-H_i(X_i)\big]\ge0 .
\tag{5}
$$
Summing is legitimate since $0\le H_i\le D(V_i,I^{[n-1]})=\operatorname{tr}V_i/n$ and these bounds sum to one. By multilinearity this replaces $B_r$ in the first slot by $\pi_r I$ for a lower bound in expectation, leaving all other slots evaluated at the same random $B_r$. Remove the conditioning and use (4) backwards. In particular, the next step uses the original joint law of $S,T$, not a claim of independence between colorings at different anchors. This gives the left side of (3) at least $\pi_r$ times its analogue with that input replaced by $I$. Induction from $D(I,\ldots,I)=1$ proves (3).

For strictness it suffices to leave two unequal parameters to the end. Take $k=2$, $r=r_1$ and $a=r_2/r\ne1$. In (5) the difference is
$$
D(V_i,g_a(X_i+V_i)-g_a(X_i),I^{[n-2]}).
$$
With $L=aI+(1-a)X_i$, the second matrix is
$$
\frac{a}{1+(1-a)v_i^t L^{-1}v_i}\,(L^{-1}v_i)(L^{-1}v_i)^t
$$
by rank-one inversion. The denominator is positive since $L+(1-a)V_i$ is positive definite. The mixed discriminant is strictly positive whenever $v_i$ is not an eigenvector of $X_i$, by the rank-one formula, completing the two independent vectors to a basis.

If the directions do not lie in $n$ lines, almost surely the uncolored cloud also has this property by density, and the invertible change defining $v_i$ preserves it. Thus some pair $v_i,v_j$ is neither parallel nor orthogonal, since pairwise distinct lines that are orthogonal number at most $n$. The pair can be chosen before revealing the labels: order the points by decreasing jump size (almost surely no ties) and take the first qualifying pair in order of increasing larger index, breaking ties by the smaller index. After fixing every other label except $\eta_i,\eta_j$, at least one choice of $\eta_j$ makes $v_i$ not an eigenvector of $X_i$: changing it adds $V_jv_i$ to $X_i v_i$, not parallel to $v_i$. Both choices have positive probability, proving strictness. $\square$

## 3. Opposite determinant moments

For $0<\beta<\alpha$ and $0<x<1$ one has
$$
\left(\frac{x}{1-x}\right)^\beta
=\frac{\sin(\pi\beta)}{\pi}\int_0^\infty r^{\beta-1}g_r(x)\,dr
$$
by the beta integral. Apply this to $B$ by spectral calculus, expand its determinant by multilinearity using a separate $r$ in each slot, and take expectations. All mixed discriminants under the integrals are nonnegative, so Tonelli applies (or first truncate the integrals). Since $\det B/\det(I-B)=\det S/\det T$, (3) gives
$$
\begin{aligned}
\mathbb E(\det S)^\beta\,\mathbb E(\det S)^{-\beta}
&=\mathbb E\det\big[(B(I-B)^{-1})^\beta\big]\\
&\ge\left(\frac{\sin(\pi\beta)}{\pi}
\int_0^\infty \frac{r^{\beta-1}}{1+r^\alpha}\,dr\right)^n\\
&=\left(\frac{\sin(\pi\beta)}{\alpha\sin(\pi\beta/\alpha)}\right)^n .
\end{aligned}
\tag{6}
$$
The inequality is strict unless the measure is supported on $n$ lines, since equality of all parameters occurs on a null set for $n\ge2$. For a spanning measure on $n$ lines, write $S$ as a fixed invertible congruence of a diagonal matrix with independent scalar stable entries; their scale factors cancel in the ratio, and the scalar case of (3)–(6) is equality. This proves sharpness. The lower bound is valid also if interpreted with an infinite left side.

## 4. Converting the volume product

Return to $\alpha=p/2$. Suppose first
$$
F(x)=\|x\|_K^p=\sum_{i=1}^m |a_i\cdot x|^p
$$
for nonzero spanning vectors $a_i$. Use the atomic measure placing mass $|a_i|^p$ at $a_i/|a_i|$. Then
$$
S=\sum_{i=1}^m s_i a_i a_i^t
$$
in law, with independent positive scalar variables $\mathbb E e^{-t s_i}=e^{-t^\alpha}$, by (1) or splitting the cloud into the separate atomic intensities. Gaussian integration in (1) gives
$$
\Gamma(1+n/p)|K|=\int e^{-F(x)}\,dx
=\pi^{n/2}\mathbb E(\det S)^{-1/2}.
\tag{7}
$$

For the polar, away from the finitely many exceptional hyperplanes $a_i\cdot x=0$,
$$
D^2 F(x)=p(p-1)\sum_i |a_i\cdot x|^{p-2}a_i a_i^t .
$$
By the rank-one determinant expansion, each variable $s_i$ occurs with exponent at most one in $\det S$. Differentiate the scalar Laplace transform, obtaining $\mathbb E s_i e^{-t s_i}=\alpha t^{\alpha-1}e^{-t^\alpha}$ for $t>0$. Independence therefore gives
$$
e^{-F(x)}\det D^2 F(x)
=\left(\frac{p(p-1)}{\alpha}\right)^n
\mathbb E\big[(\det S)e^{-x^t Sx}\big].
\tag{8}
$$

The map $y=\nabla F(x)$ is bijective by strict convexity and superlinear growth, and $\|y\|_{K^\circ}=p\|x\|_K^{p-1}$ by norm duality. Change variables on the open chambers of the exceptional arrangement; the Hessian is positive definite there. No missing image contributes volume: stratify the hyperplanes by which of the forms vanish and the signs of the rest. On each lower-dimensional stratum the gradient restricts to a smooth map, since the vanished forms contribute identically zero to it. Its image has $n$-dimensional measure zero. Thus by (8), Tonelli and Gaussian integration,
$$
\begin{aligned}
p^n\Gamma(1+n/q)|K^\circ|
&=\int e^{-(\|y\|_{K^\circ}/p)^q}\,dy\\
&=\int e^{-F(x)}\det D^2 F(x)\,dx\\
&=[2(p-1)]^n\pi^{n/2}\mathbb E(\det S)^{1/2}.
\end{aligned}
\tag{9}
$$
Combining (7) and (9),
$$
|K|\,|K^\circ|=
\frac{(2\pi(p-1)/p)^n}{\Gamma(1+n/p)\Gamma(1+n/q)}
\,\mathbb E(\det S)^{1/2}\,\mathbb E(\det S)^{-1/2}.
\tag{10}
$$
Since $1/2<\alpha$, (6) applies with $\beta=1/2$. The coordinate vectors give $K=B_p^n$ and equality in (6), so this is precisely the claimed volume-product bound. Explicitly, substituting into (10) gives
$$
\frac{(4\pi(p-1)/(p^2\sin(\pi/p)))^n}
{\Gamma(1+n/p)\Gamma(1+n/q)}
=|B_p^n|\,|B_q^n|
$$
by the gamma reflection formula and $|B_t^n|=(2\Gamma(1+1/t))^n/\Gamma(1+n/t)$.

## 5. All subspaces and equality

For a general finite-dimensional subspace choose basis functions $f_1,\ldots,f_n$ of the subspace and set $v=(f_1,\ldots,f_n)$. Pushing forward $|v|^p$ times the underlying measure by $v\mapsto v/|v|$ off $v=0$ gives a finite measure $\sigma$ on the sphere and
$$
\|x\|_K^p=\int |u\cdot x|^p\,d\sigma(u).
$$
It is spanning since this is a norm. Choose finite-valued Borel maps of the sphere to itself tending uniformly to the identity, and let $\sigma_j$ be the pushforwards. The corresponding norm powers converge uniformly on the sphere, hence for large $j$ they are positive there and the associated bodies and their polars converge in Hausdorff distance.

For the determinant comparison, use the same maps on the directions of the two independent clouds for $S,T$, retaining the jump sizes. The resulting matrices $S_j,T_j$ have the required laws and converge almost surely, by the finite sum of jump sizes. Apply (10) to the approximating bodies and use Fatou's lemma on $\sqrt{\det S_j/\det T_j}$. It follows that $|K|\,|K^\circ|$ is **at least** the right side of (10) for the limiting stable matrix. This direction suffices, including for equality: by (6) it is strictly above the $\ell_p^n$ value unless $\sigma$ is supported on $n$ lines. In the latter case the directions are independent, and absorbing the positive masses into the linear forms gives a linear image of $B_p^n$. Conversely these images attain equality by affine invariance.

## Reproducibility

No computation or numerical approximation is used in the proof. The [review](../../../review/reports/r192.md) records the checks on the constants, strictness and limiting argument.

## Reviewed companion from the December campaign

PASS R192 upgrade lead only. New global fixed-dimensional near-p=2 both sides real and complex-linear, equality exactly linear Lp cross, relative deficit comparable (p−2)^2 angular transport², no uniform dimension window or real p>2 global. AIM 2010 Problem12 real 1<p<2 prior main; Lutwak–Yang–Zhang separate volumes/determinant sampling prior. Reviewed Lewis normalization minimization; squared determinant sampling marginals by wedge contractions; cross frame polar correction and isotropic mass discrepancies control squared Wasserstein cost by D=∫∫s²(1−s²), converse Lipschitz wedge product. Spherical support-polar second variation, radial Gaussian lift, Hermite correlation positive kernel degree≥4, fourth chaos nonzero via moment recurrence; kernel comparable D. Relative cubic remainder essential: uniform W2,r kernel derivatives p near2 from projection density, interpolate isotropic measures and support-volume formula plus divergence-free cofactor; second t derivative bounded by squared W1,r directional discrepancy O(D), cross first derivative direction stationary by sign/phase symmetry, O(D) via quadratic Taylor, so p³ relative remainder. This suffices strict fixed window. Three extra companions (exact splitting coefficients, all-p local complex moduli, optimal real moduli) are separate longer quantitative theorems not independently checked here; preserve pending, not automatically certified by lead review.  **Companion audit completed PASS all three.** Real optimal moduli: R192 stable Poisson matrix color replacement conditional mixed-discriminant excess, projected inverse block and independent two-jump Bernoulli variance give bounded-anchor coercive pair defects, uniform angular distortion and isotropic determinant sampling reclusters. Large-anchor r∼[L*/θ,θ^-2] size event/background positive, tiny color-one smaller jumps, Schur inverse wedge ∼θ/a and multiplier ≥ca produce θ²∫r^(1/2−p)dr, exact seam 3/2. Means tensor cancellation improves axis realignment O(δ); Jensen and area-measure normal strip O(t^(p−1)) yield matching transport upper, Banach–Mazur bound, symmetric split example and signed-permutation derivative exclusion sharp. Complex local moduli: convex conjugate exact gap centered at cell means, transverse scatter equivalent true orthogonal/unitary cross cost; Gamma mean-preserving spread and spherical |s+tω|^p averaging strict convex/concave in t^p gives positive directional score. Good-band inverse Hessian controls optimizer loss O(S²), transverse moments positive or divergent, parallel loss controlled, uniform quadratic lower. Singular regimes recover ψ via pair sampling of truncated cell directions (concavity of conjugate gap), center removal near-identity average error O(S), single split Bregman lower on dual radial strip b∈[ρ,2ρ] or [ρ,b0], integration exponent p+d(p−1) gives complex seam 4/3 versus real 3/2. Upper by evaluating conjugate at reference dual optimizer and same radial strips; local rigidity by Hessian/null or centered directional difference representation uniqueness; sharp BM examples. This is local all fixed p≠2 (real lower range global in real companion), not global p>2 or general complex minimum. Exact cross-splitting coefficient: arbitrary bounded centered real V_i, conjugate optimizer identity, dominant singular one-coordinate profile p<3/2, overlapping strips negligible, integrable tail; exact profile energy via derivative inverse identity and cancellation of translated tails equals quarter ∫(j_p(t+1)−j_p(t))² times pair moment, Plancherel gamma factor correct. At p=3/2 log coefficient from outer band and optimizer error O(ε^(4−2a)); a→1. For p>3/2 dominated quadratic primal/dual moments and gamma ratio derivative strictly positive. Attach all three as quantitative companions to R192, not new independent rank and no global all-p claim. See [lp-subspace-volume-product-sharp-beyond-two](supporting/lp-subspace-volume-product-sharp-beyond-two.md); [lp-subspace-volume-product-exact-cross-splitting-coefficients](supporting/lp-subspace-volume-product-exact-cross-splitting-coefficients.md); [lp-subspace-volume-product-optimal-complex-local-stability-all-p](supporting/lp-subspace-volume-product-optimal-complex-local-stability-all-p.md); [lp-subspace-volume-product-optimal-moduli](supporting/lp-subspace-volume-product-optimal-moduli.md).
