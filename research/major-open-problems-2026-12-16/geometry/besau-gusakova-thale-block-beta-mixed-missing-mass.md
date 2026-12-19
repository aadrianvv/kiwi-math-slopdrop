# Exact missing mass of a block-beta hull measured with another block-beta law

[Besau–Gusakova–Thäle, §5 p.35](https://arxiv.org/pdf/2411.19163#page=35) note that their uniform-sampling expected missing-volume order does not determine the Euclidean mean deficit for general beta sampling. The \(T_{1,1}\) leading equivalent alone does not determine that deficit. This companion gives the exact deficit, as part of a two-law result. For identical sampling and testing laws this recovers the Efron consequence of the prior vertex equivalent, not a new special case. For uniform sampling and Euclidean volume, BGT Corollary 1.2 gives the order and prior unweighted vertex equivalents recover the constant via Efron. The new content is the independent target law, including ordinary Euclidean volume under nonuniform beta sampling.

Let \(K=\prod_{i=1}^m B^{d_i}\) in dimension \(d=\sum d_i\ge2\). The hull \(P_n\) is built from \(n\) independent points, or a Poisson sample of mean \(n\), with product beta parameters \(\beta_i>-1\). Test its complement using the independent product beta law \(\nu_\gamma\) on the same body, with arbitrary parameters \(\gamma_i>-1\). Set
\[
 s_i=(d_i+1)/2+\beta_i,\quad s_i'=(d_i+1)/2+\gamma_i,\quad
 \rho=\min_i\frac{1+\gamma_i}{s_i},\quad
 h=\#\left\{i:\frac{1+\gamma_i}{s_i}=\rho\right\}.
\]
Then the same positive finite constant \(C\) works in both sampling models:
\[
 \mathbb E\nu_\gamma(K\setminus P_n)\ \sim\
 C n^{-\rho}(\log n)^{h-1}.                                \tag{1}
\]
In particular \(\gamma=0\) gives the raw Euclidean volume deficit after multiplication by \(|K|\); its exponent is \(-1/\max_i s_i\), and its log power is one less than the number of largest \(s_i\). Arbitrarily signed beta parameters within their probability ranges are allowed in both laws.

Choose any fixed radius \(r<1/2\). With probability at least \(1-Ce^{-c n}\) the hull contains \(rB^d\), by requiring points in a fixed finite set of small interior balls whose convex hull of arbitrary selections contains \(rB^d\). On that event the rays from the origin give a partition of \(K\setminus P_n\), up to a Lebesgue null set, into the extensions beyond the facets:
\[
 E(F)=\{t x:x\in F,\ t\ge1\}\cap K .
\]
Thus the missing mass is the sum of \(\nu_\gamma(E(F))\) over facets. We may instead sum this score over the outward empty-cap \(d\)-tuples whose positive signed offset \(h_F\) is at least \(r\); on the exceptional event the original score is at most 1 and the auxiliary score is bounded by twice the number of \(d\)-tuples (at most a fixed polynomial in the count). The expected error is exponentially small, including for the Poisson law by Cauchy–Schwarz and its count moments.

Use the cap labels, normalizations and affine charts of the [weighted facet note](besau-gusakova-thale-block-beta-weighted-facet-asymptotics.md), §§2–4. In particular at label \(t,u\), \(R_i=\exp(t_i/s_i)\), the transformed facet \(F'\) is bounded in a fixed chart box, \(R_*=\max R_i\), and
\[
 x_i=u_i+R_i^{-1}Y_i^{\mathrm{rad}}u_i+R_i^{-1/2}Y_i^\perp,\qquad
 |x_i|^2=1-Q_i(Y_i)/R_i
\]
with \(Q_i=2\tau_i-|Y_i^\perp|^2-\tau_i^2/R_i\), \(\tau_i=-Y_i^{\mathrm{rad}}\). For \(x\in F\) the entire radial extension has \(1\le t\le1/\max_i|x_i|\), and thus \(t-1\le D/R_*\) with \(D\) a uniform constant: \(1-\max_i |x_i|^2=\min_i Q_i/R_i\le C/R_*\) by choosing a largest block; also \(\max_i |x_i|\ge r/\sqrt m\) since \(h_F\ge r\). In \(Y\)-coordinates the extension is exactly the intersection of the chart domain with the convex polytope
\[
  \operatorname{conv}\big(F'\ \cup\ [(1+D/R_*)F'+D C_R]\big),
  \qquad C_R=((R_i/R_*)u_i)_i.                             \tag{2}
\]
Indeed radial multiplication by \(1+z/R_*\), \(0\le z\le D\), gives \((1+z/R_*)Y+z C_R\). For any pair of facet points used in a convex combination of the two ends of (2), rescaling their coefficients expresses the point using one \(Y\in F'\) at precisely this level \(z\). The intersected set lies in a fixed, possibly enlarged, chart box.

The target density in that box, divided by \(\prod R_i^{-s'_i}\), is the chart density (5) of the weighted facet note with its powers replaced by \(\gamma_i\); the same near-zero-volume bound proves uniform \(L^1\) bounds and \(L^1\) convergence when \(R_i\) converge in \([1,\infty]\). Thus (2) has target mass at most \(C\prod R_i^{-s_i'}\), with a positive finite limiting normalized mass on every generic retained tuple along the ordered-scale limits. In fact (2) before the intersection converges in Hausdorff distance to \(F'+[0,D]C_\infty\), \(C_\infty=((\lim R_i/R_*)u_i)_i\). This convex prism is full dimensional: its facet normal has positive radial coordinate in every divergent block of a retained limiting label, and the nonnegative \(C_\infty\) has at least one nonzero entry in such blocks. Hence indicators of the pre-intersection polytopes converge off a null boundary, and integrating the chart density gives the asserted convergence. Positivity follows by taking a relative open interior region of the limiting facet \(F'\) in the target chart domain (the density is positive on the same interior for every \(\gamma\)) and a short positive interval in direction \(C_\infty\). The limiting positive signed offset is at least 1 by the explicit \(h_F\) formula of §3 in the weighted facet note, so the cutoff at \(r<1/2\) cannot affect this local limit.

Now divide each label's expected score by \(\prod R_i^{-s_i'}\). The same factorial tuple exposure and inner cap vacancy give the bound \(C y^d e^{-c y}\), \(y=n e^{-\sum_i t_i}\). The tuple integral converges by (2), the \(L^1\) convergence of the two densities, and the identical limiting binomial and Poisson vacancy probabilities; it is positive by the open admissible tuple set in §3 of the weighted facet note and the previous paragraph. After including the angular label density the sole scale factor is
\[
 \prod_i R_i^{(d_i-1)/2-s'_i}
       =\exp\left(-\sum_i \frac{1+\gamma_i}{s_i}\,t_i\right).
\]
Integrate the \(h\) critical coordinates by their sum \(W\) and simplex proportions. Substitute \(W=\log n-\sum_{\rm noncritical}t_i-\log y\). Dividing by \(n^{-\rho}(\log n)^{h-1}\), the integrable majorant is a constant times
\[
 y^{d+\rho-1}e^{-cy}(1+|\log y|)^{h-1}
 \exp\left[-\sum_{\rm noncritical}\left(\frac{1+\gamma_i}{s_i}-\rho\right)t_i\right].
\]
Almost everywhere along this substitution each critical \(R_i\) goes to infinity. For almost every simplex proportion the relative log rates \(t_i/s_i\) of distinct critical blocks are unequal (unless there is only one), so exactly one ratio \(R_i/R_*\) tends to 1 and all others tend to zero. This supplies every local limit used above. Dominated convergence gives the absolutely convergent positive constant in (1), with the same integral for the two sampling models.