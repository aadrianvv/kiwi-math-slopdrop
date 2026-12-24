# Breaking the signed-permutation barrier by bounded blocks

Research draft. Proposed proof, pending independent review.

## 1. Statement

Use the notation of [the companion](PROOF.md) for [Busemann–Petty Problem 4](https://journals.msp.org/mscand/article/download/2869/2868/2900), in particular
\[
 M(K)=|K|^{1/n-1}\max_{|u|=1}|K\cap u^\perp|_{n-1}.
\]
For \(p\ge1\), let \(B_{d,p}\) denote the \(\ell_p^d\) unit ball rescaled to **volume one**. Take
\[
 K=\prod_i B_{d_i,p},\qquad d_i\in\{2,3\},\qquad \sum_i d_i=n.
\]

**Theorem.** Uniformly in the number and choice of blocks, as \(p\to\infty\),
\[
 M(K)\le \sqrt2\left(1-\frac{\pi^2}{12p^2}+O(p^{-3})\right).
 \tag{1}
\]
If there are at least two blocks of size two, the same expansion holds with equality, i.e. with two-sided \(O(p^{-3})\) error.

Thus for some absolute \(\delta>0\), in every dimension \(n\ge2\) there is an unconditional volume-one body with no central hyperplane section larger than \((1-\delta)\sqrt2\). One can take a single sufficiently large fixed \(p\), pairs and at most one triple, and in even dimensions all pairs. In particular this is not just a gain tending to zero in the maximal section. The proof of (1) does not need the companion.

**Symmetry breaking.** By the [companion's lower bound](PROOF.md), the infimum of \(M\) among linearly signed-permutation-invariant bodies (even allowing just type \(D\) symmetry) tends to \(\sqrt2\). For all sufficiently large \(n\), no minimizer of Problem 4 can have this symmetry in any linear coordinates, even if the minimization itself is restricted to unconditional bodies. In the original \(M^n\) objective the improvement factor over the best such signed-permutation body is exponential in \(n\).

Ball's cube-slicing theorem gives exactly \(\sqrt2\) for the cube. The result above is a different upper construction, not a new comparison with Euclidean balls in low dimensions, nor an answer as to the exact unrestricted optimum. In particular in dimensions through four the affirmative Busemann–Petty section comparison already implies that balls minimize \(M\); see [Zhang, Corollary 6](https://arxiv.org/pdf/math/9903205#page=7) and the discussion there. The sections in (1) are real hyperplanes, not block-codimensional sections of powers of Euclidean balls as in [Brzeziński](https://onlinelibrary.wiley.com/doi/10.1002/mana.201200119).

## 2. Block geometry

Write \(t=1/p\) and \(G_a=\Gamma(1+at)\). The side of the enclosing coordinate box of \(B_{d,p}\) is
\[
 \lambda_d=G_d^{1/d}/G_1=1+O(t^2).
\]
This follows by the standard beta integral for \(\ell_p\)-ball volumes. In particular the excess volume of the box is \(O(t^2)\), uniformly for \(d=2,3\).

The density of one coordinate is
\[
 f_d(x)=H_d\left(1-|2x/\lambda_d|^p\right)_+^{(d-1)t},
 \qquad H_d=\frac{G_d^{(d-1)/d}}{G_{d-1}} .
\]
Hence by the same integral
\[
 J_d:=\int f_d^2
 =H_d^2 G_d^{1/d}\frac{G_{2d-2}}{G_{2d-1}}
 =1-\frac{(d-1)\pi^2}{12}t^2+O(t^3).
 \tag{2}
\]
Here \(\log\Gamma(1+s)=-\gamma s+\pi^2s^2/12+O(s^3)\).
If the direction is the normalized sum of one coordinate in each of two different size-two blocks, the section is exactly \(\sqrt2\,J_2\). It remains to prove the matching upper bound.

## 3. Localization, uniform in the number of blocks

For uniform independent block samples, let \(X\) be their concatenation. For all unit \(u\) the density of \(\langle u,X\rangle\) at zero is the central section area. We may restrict attention to directions giving at least \(\sqrt2(1-2t^2)\), as all other directions already satisfy (1).

For a vector \(Y\) uniform on the volume-one cube in \(\mathbb R^n\), there is a coupling with
\[
 \mathbb E|\langle u,X-Y\rangle|^2=O(t^2)
 \tag{3}
\]
for every unit \(u\). Indeed couple each uniform block maximally to its unit cube (both have volume one, with symmetric difference \(O(t^2)\) since the containing box has volume \(1+O(t^2)\)). Use independent couplings for the blocks. The differences are centered, with second moment \(O(t^2)\) per block since the diameters are bounded, giving (3).

The central densities then differ by \(o(1)\) uniformly. For clarity, both one-dimensional laws are even log-concave with variance \(\to1/12\) uniformly by (3). A density of this kind with central height \(H\) drops to at most \(H/2\) by \(1/H\) by integration, so log-concavity bounds its variance by \(O(H^{-2})\), giving \(H=O(1)\). It must stay above half-height on a fixed neighborhood of zero: a drop by a positive distance \(a\) would give total integral \(O(aH)\) by the corresponding exponential tail bound. Log-concavity now bounds the difference between central value and average over \([-\eta,\eta]\) by \(O(\eta)\) for all sufficiently small \(\eta\). For fixed \(\eta>0\) the two averages agree up to \(o(1)\) by (3) and bounded density, proving the claim.

By [Melbourne–Roberto, Theorem 2](https://arxiv.org/pdf/2109.03946#page=1), the stability theorem for Ball's cube slicing, the two largest coordinate magnitudes \(\alpha,\beta\) of \(u\) tend uniformly to \(1/\sqrt2\). Thus
\[
     r=\sqrt{1-\alpha^2-\beta^2},\qquad D=|\alpha-\beta|+r
\]
both tend uniformly to zero.

We need the stronger conclusion
\[
                     D=O(t^2).
 \tag{4}
\]
Replace the one or two blocks containing these coordinates by their enclosing boxes. The original section area is bounded above by that for the enlarged product, which is its normalized projected density at zero times \(1+O(t^2)\). Under this normalized law the two leading terms are independent centered uniforms of interval lengths \(a=\alpha\lambda_{d_i}\), \(b=\beta\lambda_{d_j}\) and independent of the sum \(W\) of all other terms. With \(s=(a+b)/2,\ h=|a-b|/2\), the density at zero of the entire sum is
\[
  \mathbb E\frac{(s-\max\{h,|W|\})_+}{ab}
      =\frac{s-\mathbb E\min\{s,\max\{h,|W|\}\}}{ab}.
 \tag{5}
\]
This is just the length of overlap of the two intervals divided by \(ab\).

The second moment of \(W\) is comparable to \(r^2\), by unconditionality and the uniform upper and lower coordinate variance bounds. Its fourth moment is \(O(r^4)\) by the independent coordinate signs given magnitudes and the uniform coordinate bounds. Thus \(\mathbb E\min(s,|W|)\ge c r\) by Paley–Zygmund (trivial for \(r=0\)). The subtracted expectation in (5) is also at least \(h\), hence it is at least \(c'D-O(t^2)\). Meanwhile
\[
 s/(ab)=\sqrt2+O(D^2+t^2)
\]
by \((\alpha+\beta)^2=2-2r^2-(\alpha-\beta)^2\). Comparing with the assumed lower bound on the section and absorbing the quadratic term proves (4).

## 4. The two ways to realize a near-diagonal

If \(\alpha,\beta\) come from the **same** block of size \(d\), then at every fixed choice of the other \(d-2\) coordinates the remaining pair is contained in the planar \(\ell_p\) ball of radius \(\lambda_d/2\). Any line cut of this ball with normal \((\alpha,\beta)\), up to signs, has length at most the central one. Dividing by the normal length and integrating the remaining coordinates (the outside blocks have volume one), the section is at most
\[
 \frac{\lambda_d^{d-1}}{(\alpha^p+\beta^p)^{1/p}}
 \le \sqrt2\,\lambda_d^{d-1}\frac{2^{-1/p}}{\sqrt{1-r^2}}
   =\sqrt2(1-t\log 2+O(t^2)).
\]
We used the power means for \(p\ge2\) and (4).

In **different** blocks we use the following estimate. In a size-\(d\) block let \(g\) be the density of a linear form \(\alpha x_1+\langle c,x'\rangle\) with \(\alpha>0\); the other coefficients can be arbitrary. Then
\[
                        \int g^2\le J_d/\alpha.
\]
Indeed \(g(y)\) is \(1/\alpha\) times the integral over \(x'\) in the block projection of the indicators of intervals of the form \(\alpha I(x')+\langle c,x'\rangle\), where the coordinate fibers \(I(x')\) are centered intervals. Squaring and integrating gives pairwise overlap lengths, which can only increase by centering every interval. The centered density is \(\alpha^{-1} f_d(y/\alpha)\), as required.

By independence of the two leading blocks, Cauchy–Schwarz bounds their convolved density everywhere by
\[
 \sqrt{\frac{J_{d_i}J_{d_j}}{\alpha\beta}}
 \le\sqrt2\left(1-\frac{\pi^2}{12}t^2+O(t^3)\right).
\]
Here \(2\alpha\beta=1-r^2-(\alpha-\beta)^2=1-O(t^4)\) by (4), and we used (2). Averaging any remaining shifts preserves the bound. This proves (1).
