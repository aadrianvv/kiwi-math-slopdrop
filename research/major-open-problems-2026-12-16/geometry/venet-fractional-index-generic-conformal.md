# Generic zero fractional index within every conformal class

Companion to [Systolic cut pairs and fractional negative type](venet-fractional-index-systolic-cut.md). A cleave pair is a pair of distinct points joined by exactly two minimizing geodesics, with no endpoint conjugacy along either.

**Theorem.** Let \(M\) be a connected smooth closed manifold of dimension \(n\ge2\), and fix any \(x\in M\). The set of smooth metrics \(g\) for which \(x\) belongs to a cleave pair is open in the \(C^2\) topology and dense in the \(C^\infty\) topology **inside every smooth conformal class**, and hence also in the full space of metrics. The conformal perturbations attaining density can be pointwise nondecreasing as quadratic forms.

Consequently, for \(n\ge3\), in every conformal class an open dense set of metrics has zero fractional index. For every such metric, every individual kernel \(\exp(-\lambda d_g^a)\) fails positive semidefiniteness for all \(\lambda,a>0\). This conclusion applies in particular on simply connected manifolds (including spheres with perturbed metrics). In dimension two the same argument yields only the absence of negative type and of that exponential kernel for \(a>1/2\); there is no all-exponent claim for arbitrary surface metrics.

## 1. Producing a pair

Choose a farthest point \(y\) from \(x\) in the original metric \(g\). There must be at least two minimizing geodesics from \(x\) to \(y\), without any conjugacy hypothesis. Here is a direct proof of the only fact needed from differentiability of the distance. Suppose the minimizer is unique and let \(v\) be its forward unit tangent at \(y\). Put \(y_t=\exp_y(tv)\). For fixed small \(r>0\) less than one quarter of the injectivity radius and less than \(d_g(x,y)/2\), let \(z_t\) be the point \(r\) before \(y_t\) on any minimizing geodesic from \(x\). By compactness of initial velocities and uniqueness at \(t=0\), \(z_t\to z_0\), the point \(r\) before \(y\) on the original minimizer. Thus
\[
 d_g(x,y_t)-d_g(x,y)\ \ge\ d_g(z_t,y_t)-d_g(z_t,y)
 =t(1+o(1)).
\]
The last equality uses ordinary smooth distance in a neighborhood of \((z_0,y)\), whose derivative in the \(v\) direction at the second point is \(1\). This contradicts maximality. In particular this proof does not infer a smooth distance at a potentially conjugate \((x,y)\).

Choose two of the minimizing arcs \(\gamma_1,\gamma_2\). They are embedded on their interiors, and their interiors are disjoint. Indeed, a crossing can be spliced into a minimizing broken curve from \(x\) to \(y\), which must be a smooth geodesic; identical velocity there forces both original arcs to agree by uniqueness. The splice has exactly the minimum length because at the crossing each prefix has length equal to the distance from \(x\).

Write \(K=\gamma_1\cup\gamma_2\) for the union of the two closed arc images. There exists smooth \(f\ge0\) with zero set exactly \(K\) and with \(\operatorname{Hess}_g f\) positive definite on the normal bundle to each arc over a nonempty open interior subarc. In detail, first sum a countable family of nonnegative smooth bumps supported off \(K\), positive on a covering of \(M\setminus K\) and with weights chosen to make the sum converge in each \(C^k\). For example bound the \(j\)-th scaled bump by \(2^{-j}\) in \(C^j\). The resulting \(f_0\) has exact zero set \(K\); its Hessian is positive semidefinite there. Choose separately small tubular charts around interior subarcs, with support disjoint from both endpoints and the other arc. To \(f_0\) add a nonnegative compactly supported cutoff times the squared transverse coordinate in each chart, with cutoff positive at an interior subarc. These additions vanish on \(K\) and have positive definite normal Hessian on the chosen subarcs. This construction needs no smoothness of \(K\) at its two junctions.

Now \(g_\epsilon=e^{2\epsilon f}g\), \(\epsilon>0\), converges to \(g\) in \(C^\infty\). Distances cannot decrease, and the two arcs have unchanged length. Any new minimizing arc must therefore have already minimized for \(g\) and have all its points in \(K\). The only such old arcs are the two chosen ones, since their interiors are disjoint and geodesics cannot switch at their common endpoints. Hence the new metric has exactly these two minimizing arcs between \(x,y\).

## 2. Removing endpoint conjugacy

Parametrize either chosen arc \(\gamma\) with constant speed on \([0,1]\). At every point of \(K\), \(f=df=0\). For every smooth Dirichlet variation field \(V\) along \(\gamma\), differentiate the energy
\[
  \tfrac12\int_0^1 e^{2\epsilon f(\sigma(t))}|\dot\sigma(t)|_g^2\,dt
\]
twice on an endpoint-fixed variation \(\sigma\) of \(\gamma\). Since both metrics have \(\gamma\) as stationary, it gives
\[
 I_{g_\epsilon}(V,V)=I_g(V,V)+\epsilon\int_0^1|\dot\gamma|_g^2
              \operatorname{Hess}_g f(V,V)\,dt.
\]
The original index form is nonnegative because \(\gamma\) was minimizing. If the new endpoints were conjugate, a nonzero Dirichlet Jacobi field for \(g_\epsilon\) would make the left side zero. Both right-hand terms are nonnegative. By polarization of the nonnegative form, \(I_g(V,V)=0\) gives \(I_g(V,W)=0\) for every Dirichlet \(W\), so \(V\) is also an original Jacobi field. Its tangential component is affine in constant-speed time and vanishes at both endpoints, hence is identically zero. The Hessian term now forces the purely normal \(V\) to vanish on the protected subarc, contradicting uniqueness for the Jacobi equation. Thus neither branch is conjugate at its endpoints.

## 3. Openness and relation to prior work

At a cleave pair \((x,y)\), the two preimages of \(y\) under \(\exp_x\) corresponding to its minimizing arcs are regular. Each has an inverse branch in a neighborhood of \(y\), and these inverse branches persist, with nonconjugate endpoints and continuous lengths, for \(C^2\)-small changes of metric: geodesic flow and its differential on compact sets depend continuously on the metric in \(C^2\), and the local inverse theorem is uniform under that \(C^1\)-small change of the exponential map. All minimizers for \(y'\) near \(y\) and a metric near \(g\) must come from the two branches. Otherwise compactness of bounded initial velocities and continuity of distance and exponential maps would give an old minimizing velocity outside the two branch neighborhoods. The two endpoint gradients of these lengths at \(y\) are the two distinct terminal unit tangents; if they agreed the arcs would coincide by uniqueness backward. Along a short transverse coordinate interval through \(y\), the branch length difference therefore takes opposite signs at its ends. These strict signs persist under metric perturbation; an intermediate point has equal branch lengths and hence exactly two nonconjugate minimizers. This proves openness with the same fixed \(x\). The kernel claims now follow from the companion's ordinary-cut packet theorem.

For context, [Buchner, *The structure of the cut locus in dimension less than or equal to six*](https://www.numdam.org/item/CM_1978__37_1_103_0/) obtains far more detailed stable cut-locus structures in low dimension; our much narrower pair-existence assertion works in every dimension with conformally prescribed perturbations. [Bhowmick–Itoh–Prasad, *Hausdorff stability of the cut locus under \(C^2\)-perturbations of the metric*](https://arxiv.org/abs/2503.19413) studies stability of the whole cut locus in Hausdorff topology, rather than the present conformal density statement. In the nonsimply-connected case the topological alternative in the companion uses a systolic pair without perturbation. The exclusion of a third minimizer in that argument is already [Venet, arXiv:1612.05984, Appendix A.2 Lemma 4 (used in §4.3)](https://arxiv.org/pdf/1612.05984#page=20); the high-frequency two-packet result and this generic all-power consequence have a different scope from his Lévy (power one) theorem.
