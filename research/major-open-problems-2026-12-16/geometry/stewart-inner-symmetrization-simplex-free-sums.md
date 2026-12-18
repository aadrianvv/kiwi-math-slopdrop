# The Stewart simplex bound for centroid intersections of marked simplex free sums

Research draft, December 18, 2026. This is about inner intersections, not the companion Fáry–Rédei bound for outer convex hulls.

For a full-dimensional body \(K\subset\mathbb R^d\) let \(g_K\) be its centroid. Write
\[
 I_{\alpha,\beta}(K)
 =|\alpha(K-g_K)\cap\beta(g_K-K)|,\qquad \alpha,\beta\ge0.
\]
For a \(d\)-simplex \(S\), the ratio \(b_d(\alpha,\beta)=I_{\alpha,\beta}(S)/|S|\) is independent of its affine shape. For \(\alpha>0\) the barycentric-coordinate formula is
\[
 b_d(\alpha,\beta)=\alpha^d
 \sum_{j=0}^{d+1}(-1)^j\binom{d+1}{j}
 \left(1-\frac{j(\alpha+\beta)}{(d+1)\alpha}\right)_+^d.                   \tag{1}
\]
Indeed writing \(x=\alpha\sum_i(\lambda_i-1/(d+1))v_i\) with \(\lambda_i\ge0,\sum\lambda_i=1\) and \(v_i\) the simplex vertices, membership in the reflected dilate says \(\lambda_i\le(\alpha+\beta)/((d+1)\alpha)\); inclusion–exclusion gives (1). The case \(\alpha=0\) has ratio zero. In particular \(b_2(1,1)=2/3\) and \(b_3(1,1)=1/2\).

**Theorem.** Let \(\mathbb R^d=\bigoplus_i E_i\) with blocks of positive dimensions. In each \(E_i\), let \(S_i\) be a full-dimensional simplex with an arbitrary mark \(c_i\in S_i\), and let \(K=\operatorname{conv}\bigcup_i(S_i-c_i)\) be their free sum. The inequality
\[
 I_{\alpha,\beta}(K)\ \ge\ b_d(\alpha,\beta)|K|                            \tag{2}
\]
holds for all \(\alpha,\beta\ge0\). The same result holds when one additional complementary block carries an arbitrary centered symmetric convex body. In particular (2) applies to every full-dimensional \(d\)-polytope with at most \(d+2\) vertices, and to asymmetrically marked crosspolytopes and free sums of arbitrarily many higher-dimensional simplex blocks, with no dimension cutoff. No unrestricted Stewart theorem is asserted.

There is also a reduction with arbitrary other factors: if only specified free-sum blocks are marked simplices and the remaining blocks are any fixed bodies containing zero, moving all selected marks to simplex vertices cannot increase \(I_{\alpha,\beta}\), and preserves \(|K|\). The output is an iterated pyramid over the free sum of the remaining blocks.

## 1. Reflection-paired parallel-chord movement

All claims are affine invariant after applying the same determinant factor to volumes; take complementary blocks orthogonal. For each factor \(A_i\) containing zero write \(p_i\) for its gauge, possibly \(+\infty\) in directions outside its positive hull. The free sum consists of all \(y=(y_i)_i\) with \(\sum_i p_i(y_i)\le 1\). The usual product-gauge calculation gives
\[
 |K|=\frac{\prod_i d_i!|A_i|}{d!},\qquad
 g_K=\frac1{d+1}\sum_i(d_i+1)g_{A_i}.                                      \tag{3}
\]
For completeness, the volume pushforward of block Lebesgue measure under \(p_i\) is \(d_i |A_i|s^{d_i-1}\,ds\) on \([0,\infty)\); integrate the product on the unit simplex. For the first moment in a given block its vector pushforward is \((d_i+1)|A_i|g_{A_i}s^{d_i}\,ds\), since the integral of the vector over \(sA_i\) is \(s^{d_i+1}|A_i|g_{A_i}\). The same beta integral gives the second identity. These facts need no interior-mark hypothesis.

Fix all but one simplex mark \(c\in S\subset E\). Within its barycentric weights, fix all weights except those of a pair of vertices \(a,b\) and preserve the sum of those two. This lets \(c\) vary along a closed segment parallel to \(e=b-a\); at the endpoints one or the other weight is zero. Write \(K_c\) for the free sum. The volume in (3) is constant. We claim \(I_{\alpha,\beta}(K_c)\) is at least its value at either endpoint (they have the same value).

Project onto the hyperplane orthogonal to \(e\). Before centroid correction, fix the other-block coordinates \(y'\), and the projection \(y_E\) in \(E\cap e^\perp\). The free-sum fiber in block \(E\) is precisely the corresponding chord of
\[
 \sigma(y')(S-c),\qquad \sigma(y')=1-\sum_{j\ne E}p_j(y'_j),
\]
or empty if some other gauge is infinite or \(\sigma<0\). At \(\sigma=0\) the only possible point in \(E\) is zero. For \(\sigma>0\) this follows directly from the sum-of-gauges formula, or from nesting of \(\lambda(S-c)\) for \(\lambda\in[0,\sigma]\). Because the transverse projection of the moving mark is constant, the set of nonempty projected fibers is independent of \(c\), and both endpoints of every nonempty fiber move affinely in \(c\) along the same direction \(e\). Formula (3) shows the same after centroid correction, since the transverse centroid stays fixed and its longitudinal position is affine. It remains true after scaling by \(\alpha>0\) and after reflecting and scaling by \(\beta>0\), on each body's fixed projected domain.

For fixed projected \(y\) in the intersection of these two domains, the candidate length of the intersection fiber is
\[
 D_y(c)=\min\{\text{two upper endpoints}\}
          -\max\{\text{two lower endpoints}\}.
\]
This is a concave function of the one-dimensional mark parameter. The actual length is \((D_y(c))_+\), not necessarily concave in general. Here the endpoint lengths coincide pointwise: the affine automorphism of \(S\) exchanging \(a,b\) and fixing its other vertices interchanges the endpoint marks \(c_-,c_+\). Its linear part takes \(S-c_-\) to \(S-c_+\), acts as identity modulo the edge line and as minus identity on that line. Extend linearly by identity on the other blocks. It sends \(K_{c_-}\) to \(K_{c_+}\) and their respective centroids to one another, preserves \(y\), and is an isometry along each parallel fiber (orientation reversing, possible shift depending on \(y\)). It therefore preserves the actual intersection length at each \(y\), for every choice of \(\alpha,\beta\). If this common length is positive, both endpoint values of \(D_y\) equal that length and concavity bounds every intermediate length below by it. If the common length is zero the lower bound is automatic. Empty projected fibers pose no restriction. Fubini proves the claim, including boundary marks.

Repeatedly choose two positive barycentric weights in a selected marked simplex and move to an endpoint, reducing its support size. All selected marks end at vertices, and the claimed volume/overlap monotonicities hold, separately for each \(\alpha,\beta\) by the same argument. An endpoint choice need not depend on the dilates. This proves the reduction with arbitrary remaining factors. If all blocks are simplices, each endpoint translated simplex contains zero as a vertex and the other \(d_i\) vertices are linearly independent in its block. The free sum is a simplex (and is an iterated pyramid over the remaining factors in the reduction), so (2) follows. The cases where a dilate is zero are trivial.

## 2. Symmetric complementary block and few vertices

For one arbitrary origin-symmetric full-dimensional factor \(B\) on \(U\), project onto the sum of the simplex blocks. Formula (3) gives zero centroid component on \(U\). Every nonempty fiber of \(\alpha(K-g_K)\) is a scaled copy of \(B\) centered at zero in the \(U\) coordinate, with scale depending only on the other gauges and the projected coordinate. The same holds for \(\beta(g_K-K)\) because \(B=-B\). Their fiber intersection is the smaller centered copy. Thus both \(|K|\) and \(I_{\alpha,\beta}(K)\) are proportional to \(|B|\), with constants independent of its shape. Replace \(B\) by the same-volume centered crosspolytope, a free sum of marked symmetric intervals. The all-simplex result applies with the unchanged ratio.

For a full-dimensional polytope with \(d+2\) vertices, its unique affine dependence has positive and negative coefficient groups, and possibly zero coefficients. Normalize the two signs to give barycentric probability vectors of the same point \(z\). After translating by \(-z\), the two sign groups are marked simplices. Each group is affinely independent by uniqueness of the affine dependence, so its translated linear span has dimension group size minus one. These two spans and the individual lines of zero-group vertices form a direct sum: the total rank is \(d\), and the two linearly independent barycentric dependencies are all the linear dependences on the \(d+2\) translated vertices. The zero-group vertices supply intervals marked at the origin, and the free sum recovers the polytope. With \(d+1\) vertices the polytope is already a simplex.

## 3. Scope and priority

[B. M. Stewart, *Asymmetry of a plane convex set with respect to its centroid*, Pacific J. Math. 8 (1958), 335–337](https://msp.org/pjm/1958/8-2/pjm-v8-n2-p12-p.pdf#page=2) proved the unrestricted \(2/3\) planar bound and on p. 337 proposed the simplex value in every dimension. This is distinct from maximizing over arbitrary center choices (the Kovner–Besicovitch problem). For a simplex the intersection formula was given by [Fáry–Rédei 1950](https://doi.org/10.1007/BF01342966); Stewart notes an error in Stein's older version. The [AIM Fourier analysis and convexity problems, no. 19](https://aimath.org/WWN/fourierconvex/fourierconvex.pdf#page=6) ask the simplex extremality question again next to the Milman–Pajor bound. [Gilboa–Haim-Kislev–Slomka, *Isobarycentric inequalities*, §4.2](https://arxiv.org/pdf/2202.07527#page=17) restate the simplex conjecture. The dimension-three all-body value \(1/2\) is not claimed here, nor a solution of the best-center question.

The class and the gauge-based centroid in (3) coincide with the earlier [outer Fáry–Rédei companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/geometry/fary-redei-simplex-free-sums.md), but its convexity of linear-shadow hull volumes does not bound inner intersections. The new ingredient is pointwise reflection-pairing of the two parallel-chord endpoints, which permits taking the positive part of a concave candidate overlap without assuming it concave. The [Guo–Guo–Su coproduct paper](https://msp.org/pjm/2015/276-2/pjm-v276-n2-p09-s.pdf) concerns support-ratio asymmetry measures rather than centroid overlap volume. Initial targeted searches for the inner simplex bound specifically on few-vertex polytopes, marked coproducts and free sums did not locate this theorem.