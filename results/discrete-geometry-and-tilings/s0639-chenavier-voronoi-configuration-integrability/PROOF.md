# Voronoi configuration volumes: Chenavier's planar question and higher-dimensional failure

Let \(P(y_1,\ldots,y_k)=\bigcap_i\{x:x\cdot u_i\le r_i/2\}\) with \(y_i=r_i u_i\ne0\), and let \(I_{d,k}\) be the \(dk\)-dimensional Lebesgue measure of the configurations for which \(P\) is bounded, \(0<|P|<1\), and each listed hyperplane gives a distinct facet. Null coincidences can be ignored. We prove:

1. In dimension two, \(I_{2,k}\le k(k-1)C^k\) for all \(k\ge3\), with one absolute \(C\). Hence both parts of [Chenavier's Question 1, thesis (2013), §4.1, p. 112](https://www-lmpa.univ-littoral.fr/~chenavier/these.pdf#page=112) are affirmative, including positive radius of convergence for the series **without** a factorial denominator. His Proposition 4.1.1 already proved the planar triangular-restricted asymptotic with an integral coefficient. The [sharp CDF and simplex note](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/analysis-probability-and-optimization/r472-chenavier-small-voronoi-cells/PROOF.md) evaluates his \(I_{2,3}\) exactly as \(6c_2=16\pi^2/15\).
2. For every \(d\ge3\), the analogous all-facet integrability fails: \(I_{d,d+1+\ell}=\infty\) whenever \((d-2)\ell\ge 2d+1\). Thus [Shi–Xia v2, Eq. (39)](https://arxiv.org/html/2607.20680v2#S3.SS2) is false in every \(d\ge3\), rather than merely an unverified route. Their normalized conditional shape factor \(A_k\) and stratum probability \(p_{d,k}\) satisfy \(p_{d,k}\mathbb E[A_k^{-k}]=I_{d,k}\): either take polar coordinates in their Eq. (28), or divide their two exact expressions for \(\mathbb P(V<v,N=k)\) by \(v^k\) and apply monotone convergence on each side, using the Gamma CDF and the configuration integral. Here the divergent strata have \(p_{d,k}>0\) by the open configurations below and their positive Poisson void factor. This failure does not affect the [unconditional density theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/analysis-probability-and-optimization/r472-chenavier-small-voronoi-cells/PROOF.md) proved by the different facet-weighted localization argument. We make no claim of optimal divergence threshold, or that all smaller \(k\) are finite in higher dimension.

## 1. The planar upper bound, uniformly in the number of facets

Consider a planar candidate in the radius sector \(\max_{x\in P}|x|=r\in[R,2R]\), \(R\ge1\). Let \(re\in P\) be farthest from 0 and take a transverse unit \(n\). For every \(x\in P\),
\[
  |x\cdot n|\le 2/r\le 2/R
\]
by the area of the triangle \(0,re,x\). On the line through \(re/2\) parallel to \(n\), choose a facet that bounds the slice above, with normal \(u_+\cdot n>0\), and one that bounds it below, with normal \(u_-\cdot n<0\). These facets exist even if the slice endpoint is a vertex: the finite halfspace description supplies at least one attaining the upper bound with positive \(u\cdot n\), and at least one attaining the lower bound with negative \(u\cdot n\). At each such support point \(re/2+w n\), compare its support value with those at \(0,re\). This gives \(w(u_\pm\cdot n)\ge(r/2)|u_\pm\cdot e|\). Consequently \(|u_\pm\cdot e|\le 4/R^2\) and \(h_P(u_\pm)\le4/R\). For large fixed \(R\), their angular distance from \(+n\) and \(-n\), respectively, is \(O(R^{-2})\), so the two associated nuclei satisfy
\[
 |y_\pm|\le 8/R,\qquad \operatorname{angle}(u_-,-u_+)\le C_0 R^{-2}.
\]
For a specified ordered choice of two labels their total product Lebesgue measure is at most \(C_1R^{-6}\): the first lies in a disk of area \(O(R^{-2})\), the second in a sector of the same disk with proportion \(O(R^{-2})\). Constants may be enlarged for bounded \(R\).

Now use \(u_+\) as transverse direction and one of its two perpendiculars \(e'\) as longitudinal axis (the segment approximation does not actually depend on which sign is chosen). Since \(|u_+-n|=O(R^{-2})\) and \(P\subset B(0,2R)\), the whole cell is within \(O(R^{-1})\) of the \(e'\)-axis. The projection of \(P\) onto that axis is an interval containing 0 and contained in \([-2R,2R]e'\); the cell's Hausdorff distance from this interval is \(O(R^{-1})\) also in the reverse direction, since every projected coordinate comes from a point in \(P\). Round its two endpoints outwards to a grid of mesh \(1/R\). Conditional on the first chosen normal this makes \(O(R^4)\) possible segments \(J\), and \(\sup_{u\in S^1}|h_P(u)-h_J(u)|\le C_2/R\). For every remaining effective nucleus, \(r_i=2h_P(u_i)\). Thus it belongs to the radial band \(\{|r-2h_J(u)|\le 2C_2/R,\ r\ge0\}\), with area bounded by an absolute constant: \(0\le 2h_J\le C_3R\) and integrate \(r\,dr\,d u\) over a radial interval of length at most \(4C_2/R\). Given the first two nuclei and a segment, the unrestricted volume of the other \(k-2\) nuclei is at most \(C_4^{k-2}\). The overall radius-sector contribution is therefore at most \(k(k-1)C^k R^{-2}\). Summing dyadically \(R=1,2,4,\ldots\) proves the bound, including the sector of radius at most 1, for which all \(r_i\le2\) automatically. Rounding and the finite label union bound suffice; a choice of farthest point need not be made measurably.

## 2. A prolate divergence construction in every higher dimension

Write \(x\in\mathbb R\) for the longitudinal coordinate and \(z\in\mathbb R^{d-1}\) for the transverse coordinates. Fix \(R\) large, put \(t=\varepsilon R^{-1/(d-1)}\) with a fixed small \(\varepsilon>0\) and \(\delta=t/R\). We describe \(k=d+1+\ell\) independent labeled halfspaces; each offset is strictly positive and corresponds to a unique nucleus \(2b u\) for a unit normal \(u\) and offset \(b\). The size parameters and neighborhoods implicit below can depend on \(d,\ell\), never on \(R\).

* **\(d\) side planes:** Fix regular-simplex directions \(v_i^0\) on \(S^{d-2}\) positively spanning the transverse space. Take each \(v_i\) in a small fixed spherical neighborhood of \(v_i^0\), \(c_i\) in a fixed small interval about 0, \(b_i\) in a fixed small interval about 1, and impose
  \[
                  v_i\cdot z+\delta c_i x\le t b_i.
  \]
  Their actual unit normals are \((\delta c_i,v_i)/\sqrt{1+\delta^2 c_i^2}\) and their offsets \(tb_i/\sqrt{1+\delta^2c_i^2}\). Each nucleus ranges over a set of volume \(\ge c\,t^d\delta=c\,t^{d+1}/R\) by spherical coordinates (longitudinal angular width comparable to \(\delta\), radial location and interval length comparable to \(t\)).
* **Back plane:** Take outward unit normal \(u^-\) in a fixed tiny cap about \((-1,0)\), offset \(t b_-\) with \(b_-\) in a fixed interval about 1. Its nucleus set has volume \(\ge c\,t^d\).
* **\(\ell\) distinct front planes:** Choose distinct vectors \(w_j\) in the transverse ball of radius \(1/10\). Take \(u_j\) and \(b_j\) in independent sufficiently small fixed neighborhoods of
  \[
       \frac{(1,2w_j)}{\sqrt{1+4|w_j|^2}},\qquad
       \frac{|w_j|^2}{\sqrt{1+4|w_j|^2}},
  \]
  respectively. Give the plane offset \(R u_{j,x}+t b_j\), positive for large \(R\). The nucleus radius is \(2R u_{j,x}+2t b_j\), comparable to \(R\), of interval length comparable to \(t\) at every allowed direction. Its range has volume \(\ge c\,R^{d-1}t\).

The side normals stay uniformly positively spanning in the transverse coordinates, so any feasible point has \(|z|\le C t(1+|x|/R)\). The back and any one front inequality yield, respectively, \(x\ge-C(t+|z|)\) and \(x\le R+C(t+|z|)\). Absorbing the term \(C t |x|/R\) for large \(R\) gives \(|x|\le 2R\) and \(|z|\le C't\). The volume is therefore at most \(C'' R t^{d-1}=C''\varepsilon^{d-1}<1\) after \(\varepsilon\) is fixed small. The origin satisfies all inequalities strictly.

Each chosen hyperplane gives an actual facet. For a side plane, set \(x=R/2\) and \(z=t(b_i-c_i/2)v_i\); at the unperturbed side choices the other side inequalities have strict slack, preserved in the fixed small neighborhoods. The back and front bounds are strict there as \(t/R\to0\). For the back plane set \(z=0\) and \(x=t b_-/u^-_x\), where every side and front inequality is strict for large \(R\). For front plane \(j\) set \(z=t w_j\) and \(x=R+t(b_j-u_{j,z}\cdot w_j)/u_{j,x}\). In the front coordinates \((x-R,z)=t(\zeta,w)\) these inequalities are exactly \(u_{j,x}\zeta+u_{j,z}\cdot w\le b_j\). At unperturbed parameters the specified point is \((-|w_j|^2,w_j)\); the slack in front plane \(i\ne j\) is \(|w_i-w_j|^2/\sqrt{1+4|w_i|^2}>0\). Fixed small neighborhoods preserve these finitely many strict inequalities. Here the back bound is strict and the side bounds are strict by \(|w_j|<1/10\), \(x/R=1+O(\delta)\), and \(b_i\) near 1, \(c_i\) near 0. A point of equality with every other inequality strict certifies a facet. All neighborhoods can be chosen open, discarding only a null set if generic position is desired.

The product mass is bounded below by
\[
 c\,(t^{d+1}/R)^d\,t^d\,(R^{d-1}t)^\ell
  =c'\,R^{\,d[(d-2)\ell-(2d+1)]/(d-1)} .
\]
The first front nucleus has radius in \([1.8R,2.1R]\) for all sufficiently large \(R\), by making the forward neighborhoods near the axis. Therefore these configuration sets for dyadic \(R\) are pairwise disjoint. The mass diverges when the displayed exponent is nonnegative, proving the higher-dimensional assertion.