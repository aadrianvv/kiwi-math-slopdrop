# Simultaneous lattice tilings with linear support volume

Proposed proof, not externally refereed.

Let \(\Lambda_1,\ldots,\Lambda_N\) be any full-rank lattices in \(\mathbb R^d\), and put \(v_i=\operatorname{covol}(\Lambda_i)\). There is a bounded, compactly supported, nonnegative measurable \(f\) with integral one such that
\[
 \sum_{\lambda\in\Lambda_i} f(x+\lambda)=\frac1{v_i}\quad\text{for a.e. }x,\quad i=1,\ldots,N,
 \qquad
 |\{f\ne0\}|\le\sum_{i=1}^Nv_i.
\tag{1}
\]
In fact one can sparsify **within the nonzero set of any starting bounded compactly supported nonnegative simultaneous tiler**, keeping its integral and hence all tiling levels. The volume bound concerns the nonzero set up to null sets, not its closure. The resulting function still vanishes outside a compact set.

This answers the uniform question of Kolountzakis–Papageorgiou in every fixed dimension \(d\ge2\): their [2021 preprint, published 2022, Question 3, §2.2 pp. 6–7](https://arxiv.org/pdf/2106.11701#page=7) asks for \(o(N^d)\) support volume for arbitrary given \(N\) lattices with \(1/2\le v_i\le2\). The convention is the measure of the nonzero set: immediately before Question 3 they identify the support volume of the indicator of a merely measurable common domain \(E\) with \(|E|\). The same question appears in [Kolountzakis's 2022 survey, §8](https://eigen-space.org/ps/gatz.pdf#page=8); see also the explicit nonzero-set convention and discussion of the original questions in [Etkind–Lev 2023, §1.2](https://doi.org/10.1112/plms.12570). Equation (1) gives \(2N\) uniformly without assumptions on intersections, relative orientation, or lattice shape. It does not settle the \(o(N)\) question in dimension one.

## 1. A local perturbation from more sites than constraints

Write \(P_i g\) for the lattice periodization of \(g\) on the quotient \(\mathbb R^d/\Lambda_i\). If \(S\) is a bounded measurable set with \(|S|>\sum_i v_i\), then there is a nonzero bounded real \(g\), zero outside \(S\), with
\[
 P_i g=0\quad(1\le i\le N).
\tag{2}
\]
In fact \(g\) can be a finite linear combination of disjoint translates of one positive-measure measurable set.

To prove this, take the additive group \(\Gamma=\Lambda_1+\cdots+\Lambda_N\) with the discrete group structure. It is finitely generated and torsion-free, hence free abelian of some finite rank, even if it is not discrete in \(\mathbb R^d\). For each \(i\) choose a bounded half-open fundamental cell \(D_i\) and a finite \(T_i\subset\Lambda_i\) with \(S\subset D_i+T_i\). Choose a finite nonempty Følner box \(F\subset\Gamma\) so large that
\[
    |F|\,|S|>\sum_iv_i\,|F-T_i|,
\]
where the quantities involving \(F\) are cardinalities. Such boxes come from the usual integer coordinate cubes on \(\Gamma\); for each fixed nonempty finite \(T_i\), \(|F-T_i|/|F|\to1\).

At \(x\in\mathbb R^d\), activate the variable \(\gamma\in F\) if \(x+\gamma\in S\). The number of active variables has integral \(|F|\,|S|\). For each \(i\), consider the partition of \(F\) by cosets of \(\Lambda_i\); there is one active equation per class \(C\) containing at least one active variable, requiring the sum of coefficients within that class to be zero. The set of \(x\) on which \(C\) is active is \(S-C\), contained in \(D_i+(T_i-C)\), of measure at most \(v_i|T_i-C|\). For fixed \(i\), the sets \(T_i-C\) from distinct classes are disjoint, since they are in distinct cosets of \(\Lambda_i\); their union is \(T_i-F\). So the integral of the number of active equations, summed over \(i\), is at most \(\sum_i v_i|F-T_i|\).

It follows that there is a positive-measure set of \(x\) with more variables than equations. Among the finitely many active subsets of \(F\), fix one subset \(F_0\) attaining this inequality on a positive-measure set \(U\). The active equations depend only on \(F_0\). Choose a nonzero real solution \(a_\gamma\) of their homogeneous system, \(\gamma\in F_0\). There is a subset \(E\subset U\) of positive measure and diameter smaller than the minimum distance between distinct points of \(F_0\) (use a countable cover by small balls; if \(|F_0|=1\), no restriction is needed). Put
\[
 g=\sum_{\gamma\in F_0}a_\gamma 1_{E+\gamma}.
\]
The translated sets are disjoint and lie in \(S\), so \(g\) is nonzero and bounded. For each \(i\), the periodizations \(P_i1_{E+\gamma}\) coincide within each coset class, and the sum of their coefficients there is zero. This proves (2). In particular \(\int g=0\).

## 2. Extreme-point sparsification

Suppose \(f_0\) is bounded and nonnegative, vanishes off a bounded set, and has the prescribed periodizations. Work in real \(L^\infty\) of its measurable nonzero set \(S_0\), extending by zero outside. Write \(c_i\) for the constant periodizations of \(f_0\), and fix \(M>\max(\|f_0\|_\infty,\min_i c_i)\). The convex feasible set
\[
  \mathcal K=\{0\le f\le M:\ P_i f=P_i f_0,\ 1\le i\le N\}
\]
is nonempty and weak-* compact. For clarity, for every \(\phi\in L^1(D_i)\) the periodization constraint is the pairing of \(f\) with the \(\Lambda_i\)-periodic extension of \(\phi\) restricted to \(S_0\). This extension is integrable there, since \(S_0\) is bounded and covered by finitely many translates of \(D_i\). Thus all the constraints are weak-* closed, and so is the order interval.

Choose an extreme point \(f\) of \(\mathcal K\) by Krein–Milman. Every feasible \(f\) has integral \(\int f_0\), because one can integrate a periodization over its fundamental cell. By nonnegativity every feasible \(f\) satisfies \(f(x)\le\min_i c_i\) a.e., giving uniform upper slack at the extreme point. If \(|\{f>0\}|>\sum_i v_i\), some \(S=\{f\ge\delta\}\) has measure exceeding that sum. Apply Section 1 to \(S\); for sufficiently small \(t>0\), the distinct \(f\pm tg\) remain feasible. This contradicts extremality and proves the volume bound.

For existence, use the standard starting tiler \(f_0=(1_{D_1}/v_1)*\cdots*(1_{D_N}/v_N)\), where each factor has integral one. Its support is bounded, its values are bounded and nonnegative, and periodizing the \(i\)-th factor proves \(P_if_0=1/v_i\). Thus \(f\) from the extreme-point step satisfies (1). The theorem preserves the prescribed levels within any given bounded nonnegative starting tiler of this form or any other.

## 3. Distinction from nearby results

The finite-group transportation discussion in Kolountzakis–Papageorgiou §4 motivates having fewer variables than marginal constraints, but does not choose compatible supports for dense real lattice orbits. The positive-measure finite patterns in Section 1 provide the needed measurable perturbations without any orbit transversal. When \(N=2,d=1\), the bound in (1) is sharp for irrational period ratios by [Etkind–Lev 2023, Theorem 2.3 and Corollary 2.4](https://doi.org/10.1112/plms.12570). [Kailing Lai, arXiv:2608.24879](https://arxiv.org/abs/2608.24879) addresses the distinct **existential** family problem for *diameter*, not a bound for arbitrary families; Section 2.1 of the original paper has arbitrary lattice families that require diameter of order \(N\). [Speegle, September 2026](https://doi.org/10.1007/s43670-026-00126-7) rounds two prescribed integer-level tilings to an indicator on orbits without asserting measurability; neither integer multiplicities nor indicator output are part of (1). No same-scope prior was located in the original article, the author survey, or targeted searches for simultaneous tiling support-volume bounds.