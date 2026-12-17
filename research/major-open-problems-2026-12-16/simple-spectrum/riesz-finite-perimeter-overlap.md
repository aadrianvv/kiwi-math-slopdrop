# A lattice-overlap criterion for arbitrary exponential Riesz spectra

Let $S\subset\mathbb R^d$ be bounded, measurable, of finite perimeter, with $|S|>0$. Write $M=\partial^*S$ for its reduced boundary, $\nu$ for its measure-theoretic **outward** unit normal, and $\sigma=\mathcal H^{d-1}|_M$. Define the set of opposite overlaps
\[
  \mathcal D=\{\theta:\ \sigma\{x\in M:x+\theta\in M,\
                             \nu(x+\theta)=-\nu(x)\}>0\}.
\]
No condition is imposed on same-orientation overlaps.

**Theorem.** Suppose $\mathcal D$ is contained in a full-rank lattice $L$. Then the following are equivalent.

1. $L^2(S)$ has a Riesz basis of exponentials with arbitrary real frequencies.
2. $S$ multitiles by $L$, i.e. $\sum_{\ell\in L}\mathbf1_S(x+\ell)=k$ almost everywhere for a positive integer $k$.

Furthermore, for every such Riesz spectrum and every ergodic invariant probability on its translation hull, if $\Gamma$ is the group of measurable translation eigenfrequencies then $S$ multitiles by $L\cap\Gamma$, the index $[L:L\cap\Gamma]$ divides $k$, and in particular $kL\subseteq\Gamma$.

The hypothesis is a genuine restriction: when opposite facets admit tangential sliding, there are usually continuously many opposite overlaps, so this is not a classification of arbitrary polytopes. The proof needs no smoothness or nullity of the **topological** boundary. The case of lattice multiplicity one in the conclusion about eigenfrequencies refers to the measurable spectrum of an ergodic hull system, not periods of the original frequency set.

## 1. Stationary comparison on a measurable set

We give the direct-integral version of the stationary method of [Ortega-Cerdà, §§2–5](https://arxiv.org/pdf/2609.18426v2), to spell out the measurable-set extension. All exponentials use the factor $2\pi i$. We use the unitary Fourier transform with **positive** sign.

Let $\Lambda$ give a Riesz basis on $S$. It is uniformly separated by applying the lower synthesis bound to differences of two exponentials (boundedness of $S$). Choose a continuous compactly supported $L^2$-normalized bump $\varphi$ with support in a ball of radius less than half the separation and whose Fourier transform is bounded away from zero on $S$. For instance shrink a nonnegative bump of nonzero integral using boundedness of $S$. On $L^2(\mathbb R^d)$ let $P$ be the Fourier multiplier $\mathbf1_S$ and $Q_\Lambda$ the orthogonal projection onto the translates of the bump at $\Lambda$, which are orthonormal. The restriction of $P$ from $\operatorname{Ran}Q_\Lambda$ to $\operatorname{Ran}P$ is an isomorphism by the Riesz property and multiplication by the bump transform. This restriction and its adjoint are bounded below, so
\[
                           \|P-Q_\Lambda\|\le\gamma<1.
\]
Indeed the two off-range norms $\|(1-P)Q_\Lambda\|,\|(1-Q_\Lambda)P\|$ are strictly less than one by Pythagoras, and their maximum is the projection distance (square the difference).

Let $X$ be the compact metrizable hull of translates in the vague counting-measure topology. As in [Ortega-Cerdà, §3, (3.3)](https://arxiv.org/pdf/2609.18426v2#page=9), $\|P-Q_\omega\|\le\gamma$ for every $\omega\in X$: translate first, then pass to strong limits, using only finitely many bumps on each compactly supported test function. Fix any ergodic invariant probability $\mu$ on $X$; the compact invariant probability set is nonempty by averaging. Write $U_y f(\omega)=f(\omega+y)$ on $\mathcal H=L^2(X,\mu)$, with spectral resolution $U_y=\int e^{2\pi i y\cdot\theta}\,dE(\theta)$.

On $L^2(\mathbb R^d_x\times X)$ let $\mathcal P,\mathcal Q$ act in the first variable by $P,Q_\omega$ respectively. Their distance is at most $\gamma$. Conjugate both by the unitary $Wf(x,\omega)=f(x,\omega-x)$, i.e. use $W^{-1}\mathcal P W,W^{-1}\mathcal Q W$, and Fourier transform in $x$ to the variable $b$. In a spectral representation of $U$, $W$ multiplies by $e^{-2\pi i x\cdot\theta}$, which becomes the shift $b\mapsto b-\theta$ after Fourier transform. Therefore the first resulting operator is decomposable with fibre
\[
                               E(S-b).
\]
Use any Borel representative of $S$; changes on Lebesgue null sets do not affect the decomposable operator by Fubini.

For the other operator write
\[
 K_\omega(x,z)=\sum_{\lambda\in\omega}\varphi(x-\lambda)
                      \overline{\varphi(z-\lambda)}
\]
for the kernel of $Q_\omega$. Then $K_{\omega+x}(x,z)=K_\omega(0,z-x)$. After conjugation the action is the integral of $B_y U_y f(x-y,\cdot)$ over $y$, with $B_y$ multiplication by $K_\omega(0,-y)$. The formula follows on bounded compactly supported tests and extends by the uniform bounds. Thus the Fourier fibres are
\[
                     M_b=\int e^{2\pi i b\cdot y} B_y U_y\,dy.
\]
The integral is strong on each vector, with uniformly bounded integrand supported in a fixed compact set of $y$, so $M_b$ depends norm-continuously on $b$. Being projection fibres almost everywhere, they are orthogonal projections everywhere. This proves
\[
                    \|E(S-b)-M_b\|\le\gamma<1
                             \quad\text{for Lebesgue-a.e. }b.        \tag{1}
\]
This use of the bump comparison does not require boundary convergence for any Fejér approximation.

As usual choose a finite control measure $\rho$ with the null sets of $E$, by summing normalized vector measures from a countable dense family with positive summable weights. Its atoms are exactly $\Gamma$, a countable group containing zero, and their spectral projections have rank one: ergodicity gives constant modulus of eigenfunctions and constancy of the ratio of any two normalized eigenfunctions at the same frequency.

## 2. Half-space blowups and a finite jump on just one side

We use the standard finite-perimeter structure theorems, e.g. Maggi, [Chapter 15](https://www.cambridge.org/core/books/abs/sets-of-finite-perimeter-and-geometric-variational-problems/reduced-boundary-and-de-giorgis-structure-theorem/C952D8706844F99D473441990E45800D) and [Chapter 16](https://www.cambridge.org/core/books/abs/sets-of-finite-perimeter-and-geometric-variational-problems/federers-theorem-and-comparison-sets/64147C5D5B68E01CE184B9D1FCFDA67B). The distributional gradient is $-\nu\sigma$; up to an $\mathcal H^{d-1}$-null set every point is either of density zero, of density one, or on $M$ with a tangent half-space blowup in local $L^1$. The boundary is countably rectifiable. For fixed $\theta$, the normal lines at $x,x+\theta\in M$ agree at almost every such $x$ for $\sigma$: cover the two rectifiable sets up to null sets by countably many $C^1$ hypersurfaces and discard pairwise transverse intersections, of dimension $d-2$ (in dimension one all normal lines already agree).

Apply Fubini to $\sigma(dx)\rho(d\theta)$. For $\sigma$-almost every $x$ and $\rho$-almost every $\theta$, at $x+\theta$ one of these density or blowup alternatives holds and in the boundary case the normal is $u=\nu(x)$ or $-u$. Furthermore the $-u$ case is spectrally supported on $\mathcal D\subseteq L$, by the very definition of $\mathcal D$ and Fubini. In particular the $-u$ spectral projection has finite rank: $L\cap(M-x)$ is finite by boundedness and discreteness. These assertions can be taken with Borel data; in particular the overlap measure defining $\mathcal D$ is measurable by integration, and $\mathcal D$ here is finite by its containment in a bounded part of $L$.

Fix such an $x$. Write $P_0$ for the spectral projection of the density-one case and $A_+,A_-$ for those of the two normal cases. The three are mutually orthogonal. We claim that
\[
                  \|P_0+A_\pm-M_x\|\le\gamma .                       \tag{2}
\]
For example take parameters $b=x+t z$ with $z$ in the ball of radius $1/4$ about $-u$ and $t\downarrow0$. For $\rho$-almost every $\theta$, the average in $z$ of the absolute difference of $\mathbf1_S(b+\theta)$ from the indicator of the density-one or $+u$ cases tends to zero. This is the density definition or the half-space blowup, since the ball is strictly in the corresponding half-space or its complement. Integrate this error against $\rho$ by dominated convergence and choose good parameters from (1) with error tending to zero. The cutoff projections converge strongly: each vector spectral measure is absolutely continuous with respect to $\rho$, and the symbols are indicators. Norm continuity of $M_b$ yields the $+$ case of (2); the opposite ball gives the other.

Each restriction of $M_x$ to $\operatorname{Ran}(P_0+A_\pm)$ is an isomorphism onto $\operatorname{Ran}M_x$, since it and its adjoint are bounded below by (2). Quotient both by the same closed image $M_x(\operatorname{Ran}P_0)$. It follows that $A_+$ has the **same finite rank** as $A_-$; we did not assume both ranks finite or take any difference of infinite ranks. In particular the count of all positive atomic hits is finite and equals the count of the negative ones (an atomless spectral piece of positive mass cannot have finite rank, by partitioning it).

## 3. Periodization and the spectral index

Put $\Delta=L\cap\Gamma$. Negative hits are in $\Delta$. Positive hits are a priori only in $\Gamma$, but for $\sigma$-almost every $x$ every such hit is also in $L$. Indeed discard from $M$ the null exceptional set in §2 and all its countably many $\Gamma$-translates intersected with $M$. At any remaining $x$, a positive hit $y=x+\theta$ is a good boundary point with the same normal. Since zero is a positive atom at $x$, there exists at least one opposite hit $z=x+\eta$ with $\eta\in\Delta$. Relative to $y$, the point $z$ is an opposite hit at $\eta-\theta\in\Gamma$, which must also belong to $L$. Hence $\theta\in L$.

Thus for $\sigma$-almost every $x\in M$ all hits in its $\Gamma$-class are in the $\Delta$-class, and the oriented normals there sum to zero. To see cancellation of the periodized gradient rigorously, in a bounded observation region the translated surfaces $M-\delta$ for $\delta\in\Delta$ form a finite family. Their oriented sum has density
\[
                  -\sum_{\delta:\,x+\delta\in M}\nu(x+\delta)
\]
relative to Hausdorff measure on their union. Translate the null exceptions once more; the sum vanishes almost everywhere by the preceding balance. Consequently $\sum_{\delta\in\Delta}\mathbf1_S(\cdot+\delta)$ has zero distributional gradient and equals a constant almost everywhere on $\mathbb R^d$. Since $|S|>0$ the constant is positive. The subgroup $\Delta$ is discrete, and if its real span were proper, the boundedness of $S$ would leave a nonempty open region uncovered. Thus $\Delta$ is full-rank and the constant is an integer $k_\Delta\ge1$.

The index $r=[L:\Delta]$ is finite, and splitting $L$ into cosets gives the $L$-multiplicity $k=rk_\Delta$. Thus $kL\subseteq\Delta\subseteq\Gamma$. Conversely, for a bounded measurable lattice multitile [Kolountzakis, *Multiple lattice tiles and Riesz bases of exponentials*, Theorem 1](https://arxiv.org/pdf/1305.2632#page=3) supplies a real exponential Riesz basis. This proves the equivalence and the hull assertion.
