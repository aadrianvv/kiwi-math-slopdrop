# Poisson cluster limits for escaping volume-preserving deformations

Research candidate, 17 December 2026. A unified version of the finitary Danzer, axial-compound-Poisson and angular-crossover results. The geometric limit describes an entire escaping \(\mathrm{SL}_d\) sequence after subsequences, not just orthogonal eccentric boxes. It is not a solution of the unrestricted Danzer problem.

Let \(X\) be a stationary simple point process in \(\mathbb R^d\), \(d\ge2\), of finite intensity \(\lambda\), which is a finitary translation-equivariant factor of a homogeneous (possibly marked) Poisson process. Finitary means its output on every fixed bounded cube is almost surely determined exactly by a finite-radius input observation relative to a conull set of allowable completions, with no tail assumption. The proof uses the equivalent-in-this-setting certified local-subset mechanism reviewed below.

**Theorem.** Suppose \(A_j\in\mathrm{SL}_d(\mathbb R)\), \(\|A_j\|_{\rm op}\to\infty\), and there is a proper linear subspace \(E\subsetneq\mathbb R^d\) and a linear map \(T:E\to\mathbb R^d\) such that
\[
           A_j|_E\longrightarrow T,\qquad
           \|A_j v\|\longrightarrow\infty\quad\text{for each }v\notin E.  \tag{1}
\]
Almost surely each affine \(E\)-coset containing points of \(X\) contains only finitely many of them. Anchor each class at its first point in a fixed lexicographic coordinate order on \(E\) and mark it by the finite offset set \(S\subset E\) of its members relative to that anchor, including zero. Let \(\Lambda_E\) be the stationary intensity measure of those marks, so \(\int |S|\,\Lambda_E(dS)=\lambda\). If \(\mathcal P\) is a Poisson process of spatial-anchor and mark pairs of intensity \(dx\,\Lambda_E(dS)\), then
\[
                A_jX\ \Longrightarrow\
                 \sum_{(a,S)\in\mathcal P}\sum_{s\in S}\delta_{a+Ts}.     \tag{2}
\]
Repeated locations on the right count with multiplicity; \(T\) need not be injective. For every fixed finite list of disjoint bounded Borel test windows, the joint counts converge in total variation. The same holds for any common sequence of translations of those windows. The **marked anchors alone**, after applying \(A_j\) to their locations and leaving their marks unchanged, converge in total variation as full marked point processes restricted to any fixed bounded spatial window.

Every escaping sequence has a subsequence satisfying (1). Thus all its subsequential counting-measure limits are of the form (2) along suitable subsubsequences. In particular for every bounded Borel \(W\),
\[
 \liminf_{\|A\|_{\rm op}\to\infty,\ A\in\mathrm{SL}_d}
           P\{X(A^{-1}W)=0\}\ \ge\ e^{-\lambda|W|}.                   \tag{3}
\]
This bound is unchanged by any moving center of \(A^{-1}W\). Among other consequences, choosing stretched unit-volume boxes and integer ergodicity rules out a Danzer process in this class.

## 1. Local subsets and finite offset classes

Introduce an independent uniform shift \(U\) of the grid of unit cubes. In each cube retain the exact output only if its conditional law given input within distance \(R\) of the cube is Dirac; otherwise retain nothing. The Dirac test is local and measurable, and on a conull event eventual certification follows from finitary coding: conditioning on a local input to which finitary determination already applies leaves only one possible output among the allowable completions. This yields \(Y_R\subset X\). Conditional on \(U\), its restrictions to regions separated by more than \(2D_R\), \(D_R=R+2\sqrt d\), are independent (they use disjoint Poisson input regions), and \(\mathbb E[Y_R(B)\mid U]\le\lambda|B|\) since \(X\) is independent of \(U\). Averaging \(U\) gives stationary joint laws by translating both grid phase and input. The missing intensity \(\delta_R\) of \(X-Y_R\) tends to zero by eventual certification and dominated convergence of the integrable count on a unit cube.

For any fixed proper subspace \(E\), \(Y_R\) has almost surely no within-class pair separated by more than \(H_R=2D_R+2\sqrt d\). Cover space by a deterministic grid of unit cubes. Such a pair would be in cubes separated by \(>2D_R\); conditional on \(U\) and the first cube's restriction, its finitely many affine \(E\)-cosets are fixed Lebesgue-null sets. The other cube's independent conditional first moment is dominated by \(\lambda\) times Lebesgue measure, hence gives them no points. Countably many cube pairs suffice. By local finiteness each \(Y_R\)-class is therefore finite.

Use stationary mass transport, averaging the uniform grid phase. Each original point in a class with a nonempty \(Y_R\) subset sends unit mass uniformly to that finite nonempty subset. Outgoing intensity is at most \(\lambda\), hence so is incoming intensity by stationarity. Every recipient in an infinite class would receive infinite mass, so no \(Y_R\) point belongs to an infinite original class, almost surely. Certification for countably many integer \(R\) exhausts \(X\), proving all original classes finite. Sending each original point's unit mass to its anchor gives \(\int |S|\,\Lambda_E(dS)=\lambda\). The Euclidean mass-transport identity used here integrates the transport over source locations and displacement; a fixed displacement preserves the spatial integral against the indicator of a unit cube, by translation invariance and Fubini.

Let \(M\) and \(M_R\) be the configurations of marked anchors for \(X\) and \(Y_R\). A class that loses no points has identical marked anchor. For each changed class, assign at most two discrepancies (one removal and one addition, even when only the mark changes at the same location) to its first missing \(X\) point. By stationary transport, marked symmetric-difference intensity is at most \(2\delta_R\). The whole offset mark of a \(Y_R\)-anchor is determined by \(Y_R\) within distance \(H_R\) of it. Consequently \(M_R\) has finite dependence range conditional on \(U\), and its conditional first moments of unweighted counts are bounded by \(\lambda\) times Lebesgue measure because \(M_R\subseteq Y_R\subseteq X\). The benchmark \(M\) does not use \(U\).

## 2. General block geometry and marked-anchor Poissonization

We prove total-variation convergence of the full marked-anchor process restricted to a bounded spatial window \(W\). Let \(s_j\) be the smallest singular value of \(A_j\), which tends to zero since the determinant is one and \(\|A_j\|_{\rm op}\to\infty\). Use one unit right singular vector \(e_j\) for \(s_j\) and its paired left vector \(f_j\), so
\[
                        f_j\cdot A_j x=s_j(e_j\cdot x).
\]
No singular coordinate need converge or agree with \(E\). If \(W\) lies in a fixed ball of radius \(M\), then \(B_j=A_j^{-1}W\) spans an interval of length at most \(2M/s_j\) along \(e_j\). A source slab of axial length \(b\) maps to a target slab of width \(s_jb\); its intersection with \(W\) has volume at most \(C_W s_jb\) by bounded section areas in that ball. Volume is unchanged by \(A_j\).

Fix \(R\). Take retained slabs of length \(b_j=s_j^{-1/2}\) in that axial interval, separated by fixed gaps larger than the conditional dependence range of \(M_R\). The discarded volume is \(O_{W,R}(b_j^{-1}+s_jb_j)=o(1)\), by multiplying the number of gaps by their target width and including an end remainder. The \(M_R\) restrictions to retained slab intersections with \(B_j\) are independent conditionally on \(U\), each with expected unweighted count at most \(C_{W,\lambda}s_j b_j=o(1)\), conditionally as well.

Within each retained slab refine by a fixed Euclidean unit-cube grid in the source space, intersected with the slab and \(B_j\). For two cube pieces from cubes farther apart than the conditional \(M_R\) dependence range, the expected ordered same-slab point pairs are bounded by \(\lambda^2\) times the product of piece volumes, by conditional independence. Sum over those pairs, or over all volume pairs without restriction: over all slabs the sum is at most \(\lambda^2 |W|\max_{\text{slab}}|\text{slab}\cap B_j|=o(1)\). For close cubes, including the same cube, differences of points lie in a fixed physical ball depending on \(R,d\). They also satisfy \(\|A_j(y-x)\|\le\operatorname{diam}W\). Use the Campbell–Palm formula for the stationary \(M_R\), unconditionally over \(U\): the expected number of anchors in \(B_j\) with such a distinct neighbor is at most the fixed expected number of anchors in \(B_j\) times
\[
 P_{M_R}^0\{\exists y\ne0:\ \|y\|\le C_{R,d},\
                             \|A_jy\|\le\operatorname{diam}W\}=o(1).
\]
The Palm list in this fixed ball is finite almost surely, and none of its members lies in \(E\), since distinct anchors belong to distinct \(E\)-cosets. Equation (1) gives convergence to zero by dominated convergence. This also covers zero anchor intensity trivially. Far and close bounds together show that deleting all \(M_R\) points in slabs with two or more costs \(o(1)\) expected points.

On \(W\) times the standard Borel mark space, each retained slab now contributes either zero or one marked spatial point. Given \(U\) these variables are independent. If the total singleton probability of a block is \(p\), its full law is within \(2p^2\) in total variation of the Poisson law with its intensity measure: compare counts zero, one and greater than one, with identical location/mark law conditional on a singleton. Summing errors gives \(o(1)\) since \(\max p=O_{W,\lambda}(s_j b_j)\) and \(\sum p\le\lambda |W|\). The conditional Poisson intensity sum is within expected total-variation mass \(2\delta_R |W|+o(1)\) of the benchmark \(dx\,\Lambda_E(dS)\) on \(W\). Indeed the benchmark is the mean restriction of the original marked-anchor process after \(A_j\), independent of \(U\) and unchanged by the determinant-one map. Compare it by the marked symmetric difference, gaps, and removed multiple blocks. Independent Poisson measures can be coupled by the common part of their intensities plus the two difference parts, at cost at most the mass discrepancy. The same local coupling from \(M\) to the categorical process costs at most \(2\delta_R |W|+o(1)\). First \(j\to\infty\), then \(R\to\infty\), proves the claimed window TV. Only one paired singular direction for each matrix was used; this handles arbitrarily skew, nonorthogonal deformations without assuming any convergence of singular directions.

## 3. Restoring whole classes, including repeated positions

At a spatially transformed anchor \(a\), the actual children lie at \(a+A_j s\), \(s\in S\); the limit children lie at \(a+Ts\). For any \(B<\infty\), discard marks with \(\max_{s\in S}\|s\|>B\). The expected number of their children contributing to any window \(W\) is at most
\[
             |W|\int_{\max\|s\|>B}|S|\,\Lambda_E(dS),
\]
for both laws, by integrating the stationary spatial anchor location, with determinant-one transformation in the original law. This tends to zero as \(B\to\infty\), with no diameter moment requirement. For bounded span, the actual and limiting children of anchors that can contribute to \(W\) all come from anchors in one fixed bounded spatial enlargement, because \(A_j|_E\to T\). Couple the marked anchors there by §2. On coincidence of the coupled anchors compare membership in each target window; under the Poisson anchor law the expected number of differing indicators is bounded by
\[
 \int_{\max\|s\|\le B}\sum_{s\in S}
              |(W-A_js)\triangle(W-Ts)|\,\Lambda_E(dS)\ \longrightarrow\ 0.
\]
Use \(L^1\) translation continuity and domination by \(2|W||S|\). Multiplicities are included in this sum; no distinctness of \(Ts\) was assumed. Apply this to a finite family of windows, then let \(B\to\infty\), proving joint count TV. Stationarity gives the claim for any common moving spatial translation; equivalent original-window translations follow by applying \(A_j\). The entire process converges vaguely, by approximation in Laplace functionals on compact windows and uniform intensity \(\lambda\); this intensity also gives tightness on every compact exhaustion, and the limit is locally finite by the same first moment. TV of the full child point pattern is not claimed (exact within-class displacements can change).

## 4. Extraction, vacancy and concrete cases

To extract (1) from any escaping sequence, divide \(A_j\) by its operator norm and pass to a nonzero norm-one matrix limit. Vectors not in its kernel diverge under \(A_j\). Restrict \(A_j\) to this kernel. If the restricted norms are still unbounded, pass to a subsequence on which they diverge, renormalize on that subspace, and restrict to the new proper kernel. Repeat. At each step all vectors discarded earlier still have diverging images. In at most \(d\) steps there is a terminal proper subspace \(E\) on which the norms are bounded; extract operator convergence there to \(T\) (the zero subspace is allowed). This proves (1).

The limiting vacancy probability for \(W\) is
\[
 \exp\left(-\int \left|\bigcup_{s\in S}(W-Ts)\right|\Lambda_E(dS)\right)
       \ \ge\ e^{-\lambda |W|},
\]
since the void event excludes exactly the indicated marked anchors and the union volume is at most \(|S||W|\). For any sequence purporting to violate (3), extract (1) and apply count TV, a contradiction. A fixed elongated sequence of volume-one compact boxes now has positive empty probability eventually. The Poisson input is ergodic under integer translations, hence so is \(X\), and some integer translate of each such deterministic box is almost surely empty. Countably many lengths suffice for the Danzer conclusion.

For the axial family \(A_{L,e}x=L^{-1}(x\cdot e)e+L^{1/(d-1)}\operatorname{proj}_{e^\perp}x\), one has \(E=\mathbb R e\), \(T=0\). The limit has masses equal to axial-class sizes. If \(e_L=e+h u+o(h)\) with \(h=L^{-1/(d-1)}\) and \(u\perp e\), instead \(T(se)=-su\). If \(e_L\to e\) but \(\|e_L-e\|/h\to\infty\), every nonzero fixed vector escapes and \(E=\{0\}\), giving ordinary Poisson convergence. The same ordinary limit holds whenever \(X\) has only singleton classes for the retained \(E\). In a two-point Poisson cluster source with fixed displacement \(s e\), these three axial regimes give coalesced pairs, separated pairs at prescribed displacement \(-su\), and ordinary Poisson, respectively.

## 5. Context

This addresses a restricted obstruction to the 1965 Danzer question, the existence of a finite-density set meeting every unit-volume convex body. Solomon–Weiss, [*Dense forests and Danzer sets*](https://www.numdam.org/articles/10.24033/asens.2303/), exclude several structured deterministic candidates; Solan–Solomon–Weiss, [*On Problems of Danzer and Gowers and Dynamics on the Space of Closed Subsets of \(\mathbb R^d\)*](https://doi.org/10.1093/imrn/rnw204), prove the independent impossibility of uniformly bounded intersection multiplicity. Neither says that an escaping volume-preserving deformation of a locally coded stationary process has Poisson clusters with the exact affine-coset marks above. Classical independent thinning or random-displacement Poissonization changes the process by additional randomness, unlike these deterministic deformations. Targeted searches located those adjacent limits but no matching classification. Priority is provisional. The theorem does not cover ordinary weak mixing, arbitrary measurable factors without intensity approximation by local subsets, or unrestricted finite-density Danzer sets.
