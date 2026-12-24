# Marginal allocation tests characterize diffuse mass-stationarity with one Poisson background

**The original problem.** [Last and Thorisson (Ann. Probab. 37 (2009), 790–813), Problem 7.7, printed p.812](https://arxiv.org/pdf/0906.2062#page=24), asks whether the diffuse allocation characterization with independent stationary backgrounds remains valid when only the original ambient law \(Q\), not the joint law with the background, is assumed invariant. The marginal variant already appears in [their November 2007 preprint, Remark 8.7, p.20](https://publikationen.bibliothek.kit.edu/1000010936/1010653#page=20). The answer is affirmative throughout the stated second-countable locally compact abelian setting, even with a **single fixed independent stationary background**, a homogeneous Poisson process with two independent uniform marks at each center. No finiteness of \(Q\) beyond sigma-finiteness, finite intensity, or standard-Borel hypothesis on the ambient space is needed.

This is not the previously addressed all-Markov-kernel question P7.3. [Last–Thorisson 2015, Theorem 7 and its equation (13)](https://arxiv.org/pdf/1405.7566#page=12) give the joint-background result in \(\mathbb R^d\), using cyclic mass coordinates in translated boxes, and explicitly describe it as a partial resolution of P7.6. We use mass coordinates too, but replace whole-box rotations by selective exchanges between two mass subtypes, so no joint invariance is needed. Their [2011 Bernoulli and Cox characterization](https://doi.org/10.31390/cosa.5.2.01) supplies related discrete and Cox background results, not the independent-background marginal assertion in its [authors' contemporary account](https://publications.mfo.de/bitstream/handle/mfo/3092/OWR_2008_47.pdf?isAllowed=y&sequence=1#page=19). [Last–Mörters–Thorisson, Theorem 3.1](https://arxiv.org/pdf/1112.5373#page=9) already treats diffuse mass-coordinate shifts on the line under their two-sided infinite-mass assumption. [Kriebel (2026)](https://doi.org/10.5281/zenodo.23180194) gives the all-measure-only-Markov test P7.3; its separation into periodic and nonperiodic displacement tests is close, but those tests are not realized there by pointwise preserving allocations with an independent background. The background-free diffuse counterexample [Ferudun (2026)](https://eulersolve.org/papers/amr-098-0008/) concerns P7.5 and does not have the hypothesis here. No earlier proof of the marginal independent-background assertion was located.

## 1. Statement

Let \(G\) be a locally compact second-countable Hausdorff abelian group, \(\lambda\) Haar measure, and \(\theta_s\) a jointly measurable action on any measurable space \((\Omega,\mathcal F)\). Let \(\xi\) be a covariant Radon random measure, meaning \((\xi_{\theta_s\omega})(A)=\xi_\omega(s+A)\), and let \(Q\) be sigma-finite with \(Q\)-almost surely nonzero diffuse \(\xi\). Independently sample a Poisson background \(Y\) of intensity \(\lambda\) with marks in \((0,1)^2\) of independent uniform coordinates. Assume that for every measurable equivariant allocation \(\tau(Y,\xi,s)\) that preserves \(\xi\) for each fixed input configuration, the law of \(\theta_{\tau(Y,\xi,0)}\omega\) under \(Q\otimes\operatorname{Law}(Y)\) is \(Q\). Here equivariance means simultaneous translation of the background, mass pattern, source and destination; the allocation may ignore the background, and does not inspect any original mark besides \(\xi\). In the discrete group case the nonzero diffuse hypothesis is impossible; otherwise the homogeneous Poisson locations are simple.

Then \(Q\) is mass-stationary. We prove exactly the [joint Mecke identity (2.7)](https://arxiv.org/pdf/0906.2062#page=7): \(Q(d\omega)\xi_\omega(dt)\) is invariant under \((\omega,t)\mapsto(\theta_t\omega,-t)\). The original equivalence of Mecke, Palm and mass-stationarity finishes this direction. Conversely, if \(Q\) is the Palm measure of \(\xi\) for a stationary measure \(P\), then \(Q\otimes\operatorname{Law}(Y)\) is the Palm measure for the same \(\xi\) on the stationary product \(P\otimes\operatorname{Law}(Y)\); the allocation invariance from Last–Thorisson Theorem 4.1 even gives joint invariance. Thus the same result also implies the original P7.6 beyond the previously proved Euclidean joint version.

## 2. An exact two-subtype exchange inside a finite cell

Let \(\zeta\) be a finite diffuse measure in a cell, and let \(A_1,A_2\) be disjoint Borel subsets of it of masses \(a_1,a_2\). There is a measurable \(\zeta\)-preserving allocation depending on two independent uniform marks which holds outside these subsets and, for *each* point of \(A_i\), has averaged jump subkernel
\[
           \mathbf 1_{A_{3-i}}(z)\,\zeta(dz)/\max(a_1,a_2)              \tag{1}
\]
when \(\max(a_1,a_2)>0\), otherwise zero. This statement is pointwise in the test source, not just almost everywhere for \(\zeta\).

For positive \(a_i\), fix a Borel injection of \(G\) into \((0,1)\). The unnormalized distribution function of the \(\zeta|_{A_i}\)-pushforward is continuous; evaluating it at the encoded source gives a mass coordinate, reduced modulo \(a_i\). It pushes \(\zeta|_{A_i}\) onto Lebesgue measure on \([0,a_i)\). The generalized inverse gives a Borel quantile map back to \(A_i\) for Lebesgue-almost every coordinate, respecting the coordinate almost everywhere. These maps are jointly Borel in the finite restricted measure and the variables: the distribution function is measurable by kernel integration, and the generalized inverse is computable by an infimum over rationals, followed by the Borel inverse of the injection. Use a failure symbol on the null set of quantiles outside the encoded subset.

Rotate each mass coordinate independently by its mark times \(a_i\), modulo \(a_i\). Select in both rotated intervals the initial interval of length \(\ell=\min(a_1,a_2)\). Exchange selected points at equal rotated coordinates, using the other mark to undo rotation and the other quantile to obtain the point. Unselected sources hold; a failed quantile also holds. For every fixed pair of marks, each selected restriction is sent to the other selected restriction, apart from null sets; all failures have null source mass. Thus the deterministic allocation preserves \(\zeta\). For any particular source in \(A_i\) its rotated coordinate is uniform by its own mark, even if the source is individually exceptional for the deterministic quantile. Its selection probability is \(\ell/a_i\), and conditional on that coordinate the target is distributed as \(\zeta|_{A_{3-i}}/a_{3-i}\) by the independent other mark. This gives (1). If \(a_i=0<a_{3-i}\), send the zero-mass source subset to a uniform sample of \(\zeta|_{A_{3-i}}\) using the corresponding target mark, and leave the positive-mass subset fixed. This is still a deterministic preserving allocation for each mark and yields (1) on both subsets. If both masses vanish, simply hold. The construction is applied in coordinates relative to the cell center; this makes it equivariant without imposing any invariance on the Borel injection.

## 3. Oriented exchange recovers reversal off the period subgroup

Fix compact \(C\subset G\) with nonempty interior. Retain the Poisson centers \(x\) with no other center in \(x+(C-C)\). Their cells \(x+C\) are disjoint, and the retained center intensity is \(\kappa_C\lambda\), where \(\kappa_C=\exp[-\lambda(C-C)]>0\), by the Poisson insertion formula. Marks of retained centers retain the independent uniform law, because retention reads only locations. The same background \(Y\) can be used for every \(C\); the preservation tests are allowed to compute different retained sets. Each rule holds at uncovered points. All location selections are measurable, e.g. by measurable enumeration of locally finite center configurations followed by the disjoint-cell test.

Let \(D_1,D_2\subset C\) be Borel, \(B\) a Borel subset of the space \(\mathcal M\) of Radon measures with vague Borel structure, and \(R\subset\mathcal M\) any Borel activation set. At center \(x\), anchor the measure \(\zeta=\theta_x\xi_\omega\) and define subtypes of the relative cell by
\[
 A_1(\zeta)=\{r\in D_1:\theta_r\zeta\in B\},\qquad
 A_2(\zeta)=\{v\in D_2:\theta_v\zeta\notin B\}.
\]
These are disjoint even if \(D_1,D_2\) overlap. Apply §2 to \(\zeta|_C\) in each cell with \(\zeta\in R\), otherwise hold. Use identity on any nondiffuse inputs outside the invariant class, if needed. This is a pointwise preserving equivariant allocation, depending on \(Y,\xi\) alone.

Invariance and subtraction of the holding contribution for a test event \(F=F_0\cap\{\xi\in B\}\) of finite \(Q\)-measure say that jump mass leaving \(F\) equals jump mass arriving at \(F\), each finite. The same equality for arbitrary \(F_0\) follows by finite-measure exhaustion, not by subtracting infinities. For the leaving side, a jump can only go from subtype 1 to 2; for the arriving side the jump must go from 2 to 1. Averaging over the independent marked centers yields the following precise identity. Put
\[
 M_C(d\omega,dr,dt)=Q(d\omega)\mathbf1_C(r)\mathbf1_C(r+t)\lambda(dr)\xi_\omega(dt),
 \qquad J(\omega,r,t)=(\theta_t\omega,r+t,-t).
\]
Here \(r=-x\) is the initial root position relative to its cell. Set \(\zeta=\theta_{-r}\xi_\omega\), which is unchanged by \(J\), and let
\[
 S=\{\xi_\omega\in B,\ \xi_{\theta_t\omega}\notin B,\ r\in D_1,\ r+t\in D_2\}.
\]
Writing \(m(\zeta)=\max_i\zeta(A_i(\zeta))\), (1) and the equal constant \(\kappa_C\) on both sides give
\[
 \int_{S\cap\{\omega\in F_0\}}\frac{\mathbf 1_R(\zeta)}{m(\zeta)}\,dM_C
 =
 \int_{J(S\cap\{\omega\in F_0\})}\frac{\mathbf 1_R(\zeta)}{m(\zeta)}\,dM_C .      \tag{2}
\]
Use zero ratio if \(m=0\). Both corresponding unweighted measures give zero to \(m=0\): on each orientation the admissible target subset then has zero mass. Because (2) holds for *every* activation set \(R\), it continues to hold with \(\mathbf 1_R(\zeta)\) replaced by \(m(\zeta)\), by equality of the pushed measures on the anchor space and monotone integration. Hence it gives **unweighted** equality on the two oriented sets.

For fixed \(B\), varying \(D_1,D_2,F_0\) tests all rectangles in coordinates \((\omega,r,r+t)\) restricted to \(\{\xi_\omega\in B,\xi_{\theta_t\omega}\notin B\}\). The measure and its reflected comparison are sigma-finite on this restriction: use finite-\(Q\) root sets further cut by \(\xi_\omega(C-C)\le n\), and use the rectangle equality with full \(D_1,D_2\) for the corresponding reflected mass. Thus rectangle uniqueness gives equality also for arbitrary marked and displacement tests on that oriented set, without countability of \(\mathcal F\). The vague Radon-measure space has a countable separating Borel family (take both orientations of a separating family). These oriented subsets therefore cover exactly \(\{\xi_\omega\ne\xi_{\theta_t\omega}\}\), and disjointification gives \(J\)-symmetry there.

Integrate out \(r\); the resulting weight of \(Q(d\omega)\xi_\omega(dt)\) is \(\lambda(C\cap(C-t))\). It is even in \(t\), and positive on \({\rm int}(C)-{\rm int}(C)\). Divide by the symmetric weight where positive. A countable sequence of compact \(C\)'s with interiors exhausting \(G\) establishes the unweighted Mecke identity off \(\{\xi_\omega=\xi_{\theta_t\omega}\}\).

## 4. Exact period shifts, even if other marks vary with the root

Let \(H_\mu=\{h:\theta_h\mu=\mu\}\) for \(\mu\in\mathcal M\). This is a closed subgroup with Borel graph by continuity of translations on the vague Radon-measure space, and \(H_{\theta_s\mu}=H_\mu\) by commutativity. Fix a symmetric compact \(C\), and let \(0\le b(\mu,t)\le1\) be any Borel selector. Put
\[
 a(\mu,t)=\frac{\mathbf 1_{C\cap H_\mu}(t)b(\mu,t)}{1+\mu(C)}.
\]
The root measure \(a(\mu,t)\mu(dt)\) has mass at most one; complete it by holding at zero. Take a jointly Borel uniform-seed realization \(h(\mu,u)\) of the completed probability kernel. One may ensure \(h(\mu,u)\in H_\mu\) for all inputs by replacing out-of-subgroup values by zero, and set it identically zero whenever the jump mass is zero. This does not change any realized distribution.

For **each fixed** seed \(u\) the rule \(s\mapsto s+h(\theta_s\mu,u)\) is a deterministic equivariant preserving allocation, needing no background. Indeed it is translation by a fixed element of \(H_\mu\) on each coset of \(H_\mu\), since \(\theta_s\mu\) is constant along that coset. It is the identity on cosets of zero \(\mu\)-mass. There are at most countably many positive-mass cosets, by local finiteness and a compact exhaustion, and the restriction to each such coset is invariant under all translations in \(H_\mu\). This proves preservation without a quotient-space disintegration.

Apply the hypothesis for each fixed seed, then integrate over the seed and cancel holding for finite-measure tests as in §3. For each marked event \(F\) this gives
\[
 \int Q(d\omega)\int a(\xi_\omega,t)\mathbf 1_F(\theta_t\omega)\xi_\omega(dt)
 =
 \int Q(d\omega)\int a(\xi_\omega,t)\mathbf 1_F(\omega)\xi_\omega(dt).
\]
Choose \(b(\mu,t)=\mathbf 1_U(-t)\) for any Borel \(U\subset G\). The restriction \(\mu|_{H_\mu}\) is a Haar multiple on \(H_\mu\) (possibly zero), hence invariant by inversion; the remaining factor \(\mathbf 1_C/(1+\mu(C))\) is symmetric under edge reversal on this part. The last identity thereby gives weighted Mecke reversal on every root-displacement rectangle. The weighted measures are sigma-finite on finite-\(Q\) root sets by the row bound and corresponding rectangle equality. Thus the identities extend to all marked tests; divide by the positive weight on \(C\cap H_\mu\) and exhaust with symmetric compacts. This proves reversal on the period part and completes the theorem.