# The density at zero of the Palm-typical Poisson–Voronoi volume

This companion uses §§1–3 of [the sharp CDF and simplex-law note](poisson-voronoi-typical-cell-small-volume.md), retaining its notation \(C_\nu\), \(V=|C_1|\), \(m=d+1\), and \(c_d\). For all \(d\ge1\) the unit-intensity volume law has a density version satisfying
\[
 f_V(v)\sim (d+1)c_d\,v^d\qquad(v\downarrow0).
\]
This is the unconditional density analogue of the conditional result of [Shi–Xia v2, Proposition 3.15, (38)–(40), and Remark 3.17](https://arxiv.org/html/2607.20680v2#S3.SS2). We do not claim their sufficient higher-facet summability condition itself: an effective facet count under small-volume conditioning gives a different domination. The unconditional lower-tail question is explicitly noted in [Xia–Shi–Liu–Wen, §VI.A and Remark 3](https://arxiv.org/pdf/2608.13615#page=20).

## 1. The facet-weighted exceptional volume is negligible

Let \(N_\nu\) be the facet count of \(C_\nu\). We prove
\[
 \mathbb E[N_\nu\,\mathbf1_{\{|C_\nu|\le1,\ N_\nu>m\}}]=o(\nu^m).
                                                                            \tag{A}
\]
Conditional on the first \(m\) ordered nuclei with last distance \(R\), let \(N_\nu^{\rm out}\) count the facets of the origin cell formed from just the independent Poisson process outside \(B(0,R)\). Deterministically \(N_\nu\le m+N_\nu^{\rm out}\): intersecting with additional halfspaces cannot make an old nonfacet hyperplane into a facet, since its intersection with the old polyhedron already had dimension less than \(d-1\) or was empty. With probability one all cells here are bounded and only finitely many nuclei are relevant, also a consequence of the cone argument below. Uniformly in \(R\ge0\) and \(\nu>0\),
\[
 \mathbb E[(N_\nu^{\rm out})^2]\le C_d[1+(\nu R^d)^2].                      \tag{B}
\]
Choose finitely many positive-solid-angle cones so for each unit direction \(w\) one of them consists of directions \(u\) with \(w\cdot u\ge1/2\); for instance use a sufficiently fine fixed net and narrow cones. If each cone in the shell \(R<|y|\le s\) has a nucleus, the cell lies in \(B(0,s)\): a point on the ray \(w\) must satisfy the inequality from a matching nucleus. For \(s\ge2R\), probability of cover failure is at most \(C_d e^{-c_d'\nu s^d}\) by the Poisson void formula and a union bound (this also proves almost sure boundedness, letting \(s\to\infty\)).

Apply the Mecke formula to the factorial moments of orders \(\ell=1,2\) of \(N_\nu^{\rm out}\), testing whether all \(\ell\) inserted nuclei are facet-defining. Write \(r\) for the largest norm of these test nuclei. If \(r\ge6R\), a cover by the **uninserted** process up to \(s=r/3\) precludes success, because the farthest test nucleus's bisector has distance \(r/2\) and cannot meet even the uncut cell on that cover event. The integrand is thus bounded by \(C_de^{-c_d''\nu r^d}\); for \(r<6R\) it is bounded by one. The small-\(r\) integral is \(O((\nu R^d)^\ell)\), while the large-\(r\) integral is at most a dimensional multiple of
\[
 \nu^\ell\int_0^\infty r^{d\ell-1}e^{-c_d''\nu r^d}\,dr=O(1).
\]
Here \(r\) is the maximum of the \(\ell\) lengths, so the volume of its sublevel set in the full product is \((\kappa_d r^d)^\ell\); the outside restriction only decreases the integral. The two factorial moment bounds prove (B).

For each fixed first tuple, the conditional probability of the event in (A) tends to zero by the neighborhood stabilization in the CDF proof: its limiting candidate \(P\) either has volume \(>1\), or is bounded, has \(m\) facets generically, and the actual cell equals it with probability tending to one. Conditional Cauchy–Schwarz and (B) show the conditional weighted expectation in (A) tends to zero as well. To integrate over the first tuple, divide the ordered density by \(\nu^m\) and bound the resulting conditional contribution by
\[
 C_d\, e^{-\nu\kappa_d R^d}(1+\nu R^d)\,\mathbf1_{\mathcal D}.
\]
The product-constraint region \(\mathcal D\) from (2) of the CDF note has finite measure, and \(e^{-\kappa_d x}(1+x)\) is bounded on \(x\ge0\). Dominated convergence gives (A). In particular, in the unit-rate model the dilation identity yields
\[
 \mathbb E[N_1\,\mathbf1_{\{V\le v,N_1>m\}}]=o(v^m).                        \tag{C}
\]

## 2. From the flower integral to the density

Let \(F_k(v)=\mathbb P(V\le v,N_1=k)\). As in [Shi–Xia v2 Proposition 2.8](https://arxiv.org/html/2607.20680v2#S2.SS2), let \(\mathcal A_k\) be the \(k\)-tuples of candidate nuclei whose origin-centered halfspaces give a bounded full-dimensional \(P\), all actively defining its facets. Its flower \(\mathcal F(P)=\bigcup_{x\in P}B^\circ(x,|x|)\) is the set of additional nuclei that would cut it. Slivnyak–Mecke counts each unordered set of \(k\) active nuclei once with the residual independent void factor \(e^{-|\mathcal F(P)|}\); here no new nucleus outside the flower can cut the polyhedron or give a new facet, and one facet determines its associated nucleus uniquely. With \(\mathcal E_k=\{\mathbf y\in\mathcal A_k:|P(\mathbf y)|\le1\}\) and \(Q(\mathbf y)=|\mathcal F(P(\mathbf y))|\), scale each candidate by \(v^{1/d}\); both cell and flower volumes scale by \(v\), and the position Jacobian is \(v^k\). This gives
\[
 F_k(v)=\frac{v^k}{k!}\int_{\mathcal E_k} e^{-vQ(\mathbf y)}\,d\mathbf y,\qquad
 0\le F_k'(v)\le \frac{k}{v}F_k(v).                                         \tag{D}
\]
Differentiation for \(v>0\) is justified using the finite integral at \(v/2\) in a small neighborhood of \(v\); polynomial factors in \(Q\) are absorbed by exponential slack. The lower derivative bound is also immediate from monotonicity of the CDF on the fixed facet stratum. The countable sum of these nonnegative continuous derivatives is a version of \(f_V\) by Tonelli. It is pointwise finite for \(v>0\) by (D) and \(\mathbb E N_1<\infty\) from (B) with \(R=0\). From (C) and (D), the sum over \(k>m\) is \(o(v^{m-1})\). When \(k=m\), the measure of \(\mathcal E_m\) is exactly \(m!c_d\), finite by the CDF result. Differentiating in (D) and using dominated convergence on this finite domain, since \((m-vQ)e^{-vQ}\) is uniformly bounded, gives \(F_m'(v)/v^{m-1}\to m c_d\).

**Consequences and scope.** In the Shi–Xia normalization \(A_m\) is the simplex stratum's cell-to-flower volume ratio and \(p_{d,m}=\mathbb P(N_1=m)\). Their exact mixture and monotone convergence of \(v^{-m}\mathbb P(\operatorname{Gamma}(m,1)\le v/A_m)\) also give the explicit critical moment \(p_{d,m}\mathbb E[A_m^{-m}]=m!c_d\). In dimension \(d\ge2\) the typical volume is not exactly any Gamma law: the lower tail would require shape \(m=d+1\), and its unit mean then requires rate \(m\); the known upper logarithmic tail rate is \(2^d\) ([Calka, *Asymptotic methods for random tessellations*, Remark 1.7](https://lmrs.univ-rouen.fr/sites/lmrs.univ-rouen.fr/files/styles/springerlnm.pdf#page=14)), which differs. The unit mean follows from \(\mathbb E V=\int_{\mathbb R^d} \exp(-\kappa_d|x|^d)dx=1\) by the void probability. This last point concerns exact laws, not data-fitting accuracy.