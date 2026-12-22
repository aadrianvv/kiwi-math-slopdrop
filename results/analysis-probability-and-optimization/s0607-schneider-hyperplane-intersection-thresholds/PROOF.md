# Schneider's random hyperplanes: sharp two-plane exponential scale and the near-linear threshold for products

Checked preparation, 19 December 2026. A high-dimensional partial answer to the extremal question, not an exact solution in fixed dimension.

[Schneider, *Discrete Aspects of Stochastic Geometry*, Problem 12.3.1, p. 15 of the author's chapter](https://home.mathematik.uni-freiburg.de/rschnei/Handbook.Schneider.pdf#page=15) (second edition of the *Handbook of Discrete and Computational Geometry*, 2004) asks for the sharp upper intersection probability for \(i\le d\) i.i.d. uniform hyperplanes through a convex body \(K\). “Uniform” is restriction and normalization of a translation-invariant hyperplane measure, not necessarily invariant under rotations; see [Schneider 1982, §1–2](https://link.springer.com/content/pdf/10.1007/BF00539838.pdf#page=2) and [Hug–Schneider 2024, §8.2](https://link.springer.com/book/10.1007/978-3-031-54104-9). The joint extremum problem goes back to Miles; Schneider proved the fixed-ball assertion and exact planar maximum \(1/2\), and reduced the case \(i=d\) to maximal affine projection-body volume. [Brannen, *Volumes of projection bodies*, 1996](https://doi.org/10.1112/S002557930001175X) disproved Schneider's proposed upper bound for that projection-body problem; we address a different range.

Write \(p_i(K,\nu)\) for the probability that the hyperplanes have a point in common in \(K\), and \(P_i(d)=\sup_{K,\nu}p_i(K,\nu)\), over full-dimensional convex bodies and the preceding hyperplane laws. Let \(\mathcal C_{d,C}\) consist of invertible affine images of products of full-dimensional polytopes whose factor dimensions \(m_j\ge1\) sum to \(d\), each factor having at most \(C m_j\) vertices. \(C\ge2\) is fixed. With natural logarithms:

**Theorem.** (i) For \(d\ge2\),
\[
 {2^{-d}\over 8d^2}\le 1-P_2(d)\le 2^{1-d}.
\]
Thus \(\lim_{d\to\infty} -d^{-1}\log(1-P_2(d))=\log2\). The value \(1-2^{1-d}\) is the exact maximum over directional laws for a crosspolytope.

(ii) Put \(i_d=\lfloor d\exp(-b\sqrt{\log d})\rfloor\) for any fixed \(b>0\). Then
\[
 \lim_{d\to\infty}\ \sup_{K\in\mathcal C_{d,C},\nu}p_{i_d}(K,\nu)
 =
 \begin{cases}
 0,&0<b<2\sqrt{\log2},\\
 1,&b>2\sqrt{\log2}.
 \end{cases}
\]
The second statement has explicit witnesses that are products of crosspolytopes, so in particular \(P_{i_d}(d)\to1\) in its \(b>2\sqrt{\log2}\) range. The vanishing statement does not extend here beyond the stated product class, and there is no assertion at equality. Allowing at most \(C m_j^\gamma\) vertices per factor, \(\gamma\ge1\) fixed, gives the vanishing conclusion for \(b<2\sqrt{\log2/\gamma}\).

## 1. Normalization, separate convexity and the product reduction

An even finite directional law on the sphere and Lebesgue offset give the translation-invariant measure, with opposed pairs representing the same unoriented hyperplane. Condition on meeting \(K\). Then the direction is weighted by its width in \(K\) and its conditional offset is uniform across that width. Conversely every even law of the conditioned direction is possible: divide by the positive continuous width and normalize the generating law. Scale directional covectors \(a\) to width \(w_K(a)=2\). Given \(i\) covectors \(a_\ell\), put \(C_\ell=\tfrac12(h_K(a_\ell)-h_K(-a_\ell))\). The normals' conditional intersection probability is
\[
 2^{-i}\operatorname{vol}_i\{(a_1\!\cdot x,\dots,a_i\!\cdot x):x\in K\}. \tag{1}
\]
This volume lies in the product of the intervals \([C_\ell-1,C_\ell+1]\), and shifts by the \(C_\ell\)'s do not affect (1). Formula (1) is also valid when the covectors are dependent, since the offset law is absolutely continuous. The setup is invariant under invertible affine transformations.

As a function of one covector with the other \(i-1\) fixed, the volume in (1), extended to unnormalized covectors with the denominator still \(2^i\), is convex and positively homogeneous. If the fixed covectors have rank \(<i-1\) it vanishes; otherwise integrate the width in the last covector over the image of the first \(i-1\), on each nonempty compact fiber. Its support-function expression makes each such width sublinear. For a product \(K=\prod_j K_j\), \(w_K(a)=\sum_j w_{K_j}(a^{(j)})\). Thus every \(a\) of width \(2\) is a convex combination of normalized single-factor covectors, with weights \(w_{K_j}(a^{(j)})/2\); ignore zero components. Replace each sampled covector independently by this mixture and apply separate convexity successively. This preserves identical distribution (and evenness when originally imposed), and cannot decrease \(p_i\). Analogously for a crosspolytope the normalized covectors lie on the boundary of the cube and can be pushed to cube vertices via their product-coordinate convex decomposition. This is a comparison over all directional laws, not an assumption that the optimizing law starts supported on the factors.

## 2. Two hyperplanes, all bodies

By the Brunn–Minkowski inequality in the two-dimensional image, replacing \(K\) by \((K-K)/2\) preserves the directional widths and does not decrease (1). Thus for the upper bound on \(P_2(d)\) take \(K=-K\) and \(L=K^\circ\). Normalized samples \(A,B\) lie on \(\partial L\) and have independent uniform offsets \(s,t\in[-1,1]\). For \(0<r<1\), put \(F(x)=\mathbb E[{\bf1}_{A+rL}(x)]\). Its support lies in \((1+r)L\), and Cauchy–Schwarz gives
\[
 r^d|L|\,\Pr(\|A-B\|_L\le2r)
 \ \ge\ {\mathbb E}|(A+rL)\cap(B+rL)|
 =\int F^2\ \ge\ {r^{2d}|L|\over(1+r)^d}. \tag{2}
\]
If \(\|A-B\|_L\le2r\), any common point has \(s-t\le2r\); the excluded corner of the square has area fraction \((1-r)^2/2\). Choose \(r=1-1/d\). Then the unconditional failure is at least
\[
 {1\over 2d^2}\left({1-1/d\over 2-1/d}\right)^d
 \ge {2^{-d}\over8d^2},
\]
using \((1-1/d)^d\ge1/4\) for \(d\ge2\).

For the crosspolytope \(K=B_1^d\), use the \(2^{d-1}\) unoriented cube sign lines with equally likely axes. Two distinct axes have both same and opposite signs across some coordinate rows. The image of \(B_1^d\) under their evaluation is then the full square \([-1,1]^2\); repeated axes give area zero. Success therefore equals \(1-2^{1-d}\). For any other directional law on the crosspolytope, §1 first replaces the covectors by sign vertices. On the resulting unoriented class weights \(s_j\), success is \(1-\sum_j s_j^2\le1-2^{1-d}\).

## 3. Large growing orders: an explicit universal construction

Put \(x=\log d\), and choose \(a\in(0,b)\) with \(a(b-a)>\log2\); this is possible exactly when \(b>2\sqrt{\log2}\). Take \(m=\lfloor e^{a\sqrt{x}}\rfloor\), \(B=\lfloor d/m\rfloor\) copies of the \(m\)-dimensional crosspolytope and, if necessary, interval factors in the unused dimensions. A hyperplane picks a crosspolytope factor uniformly and an independent uniform vector in \(\{-1,1\}^m\) as its oriented covector there. Offsets are independent uniform on \([-1,1]\). The counts across factors are multinomial. If a factor receives \(q\ge2\) draws, its image in those coordinates is the convex hull of \(m\) i.i.d. uniform sign vectors in \(\{-1,1\}^q\) and their opposites. (The independence here is across the \(m\) coordinate rows.) The image equals the entire cube if each of the \(2^{q-1}\) opposite pairs appears; consequently the conditional failure probability is at most
\[
 2^{q-1}\exp(-m\,2^{1-q}). \tag{3}
\]
Factors with zero or one draw never fail. Pick \(\varepsilon>0\) with \((b-a)(a/\log2-\varepsilon)>1\), and \(q_0=\lfloor(a/\log2-\varepsilon)\sqrt{x}\rfloor\). For \(2\le q\le q_0\), (3) is bounded by \(2^{q_0}\exp(-m\,2^{1-q_0})=o(d^{-1})\): \(m2^{1-q_0}\) grows at least as \(e^{\varepsilon(\log2)\sqrt{x}}\). The occupancy mean in each factor is \(\lambda=i_d/B=\exp(-(b-a)\sqrt{x}+o(1))\). The binomial factorial-moment bound gives \(\Pr(q>q_0)\le(e\lambda/q_0)^{q_0}\), whose logarithm is at most \(-[(b-a)(a/\log2-\varepsilon)+o(1)]x\). A union bound over the at most \(d\) factors concludes. The construction permits atoms, as in Schneider's definition; if desired an arbitrarily close diffuse-law witness for each fixed \(d\) follows from continuity of the normalized image volume and approximation on the directions.

## 4. Failure above the threshold for arbitrary factor sizes, laws and shapes in the class

For any \(q\) normalized covectors of one factor with \(V\) vertices, its centered image \(Q\) is the convex hull of at most \(V\) points of \([-1,1]^q\). If \(2^q>V\), a strict orthant of the cube has no image vertex (a zero coordinate belongs to no strict orthant). For its sign vector \(\sigma\), every vertex \(z\) and hence every point of \(Q\) satisfies \(\sum_\ell\sigma_\ell z_\ell\le q-1\). Thus the failure probability for uniform cube offsets is at least
\[
 {2^{-q}\over q!}, \tag{4}
\]
the volume fraction cut off by \(\sum_\ell (1-\sigma_\ell z_\ell)<1\).
We also need a uniform estimate when \(q\gg\log V\). For \(T\) uniform on the cube, \(T\in Q\) would imply \(\sum_\ell T_\ell^2\le\max_{v\in\operatorname{vert} Q}\langle v,T\rangle\). Hoeffding's inequality first bounds \(\Pr(\sum T_\ell^2<q/4)\) by \(e^{-c q}\) and then each probability \(\Pr(\langle v,T\rangle\ge q/4)\) by \(e^{-c q}\) with a universal \(c>0\). Thus success is at most \((1+V)e^{-c q}\), uniformly in the chosen covectors.

It suffices by §1 to bound single-factor laws. Replace the sample size by a Poisson variable of mean \(i_d/2\); the factor counts are independent Poisson of means \(\mu_j\), with total \(i_d/2\), and the factor offsets and covectors are conditionally independent marks. Success in a product is the intersection of independent factor events. Since the fixed-law success is nonincreasing in the sample size, its \(i_d\)-draw success is at most the Poissonized success divided by \(\Pr(\operatorname{Pois}(i_d/2)\le i_d)=1-o(1)\).

Allow the more general \(V_j\le C m_j^\gamma\), fixing \(C,\gamma\). If some \(\mu_j\ge L\log(2V_j)+x^{1/4}\) for a sufficiently large universal \(L\), its Poisson count \(q\) is at least \(\mu_j/2\) with probability \(1-o(1)\) uniformly. The bound \((1+V_j)e^{-cq}\) is then \(o(1)\); the product succeeds with probability \(o(1)\). Otherwise \(\mu_j=O_{C,\gamma}(x)\) for all \(j\).

Divide the factors into at most \(1+\lfloor\log_2 d\rfloor\) dyadic dimension bands \(M\le m_j<2M\), and take one band carrying total mean \(S\ge i_d/[2(1+\lfloor\log_2 d\rfloor)]\). It has at most \(d/M\) factors. Put \(\Lambda=SM/d\); factors of mean below \(\Lambda/2\) contribute at most \(S/2\), so there are at least \(S/O(x)=\exp(x-O(\sqrt{x}+\log x))\) factors of mean \(\ge\Lambda/2\). Their means are bounded by \(O(x)\). Write \(a=\log M/\sqrt{x}\), now allowing \(a\) to depend on \(d\). Since \(\Lambda\ge M\exp(-b\sqrt{x}-O(\log x))\), the bound \(\Lambda/2=O(x)\) gives \(0\le a\le b+o(1)\).

Choose \(q=\lfloor\log_2(C(2M)^\gamma)\rfloor+1=(\gamma a/\log2)\sqrt{x}+O(1)\) so \(2^q>V_j\) throughout the band. Let \(\lambda_0=\min(1,\Lambda/2)\). Each heavy factor gets at least \(q\) draws with probability \(\ge e^{-1}\lambda_0^q/q!\) by monotonicity of Poisson counts. Apply (4) to its first \(q\) independent offsets; failure of this subset forces failure of the full factor. Thus independently in each heavy factor,
\[
 \Pr(\text{failure})\ge {e^{-1}\lambda_0^q\over 2^q(q!)^2}
 \ge \exp\left[-\left({\gamma a(b-a)_+\over\log2}+o(1)\right)x\right].
\]
The error is uniform: \(a\) is bounded, \(\log\lambda_0\ge-(b-a)_+\sqrt{x}-O(\log x)\), and \(q\log(q+1)=o(x)\). For \(b<2\sqrt{\log2/\gamma}\), \(\gamma a(b-a)_+/\log2\le\gamma b^2/(4\log2)<1\). The product of the heavy-factor success probabilities tends to zero faster than \(\exp(-\exp(c_b x))\) in this second regime. This proves the claimed uniform vanishing and the sharp phase for \(\gamma=1\).

## 5. Prior scope

The conditional measure/image formula is Schneider's 1982 formula (2.1) in linear-image coordinates. [Bauer–Schneider, 1995](https://doi.org/10.2307/1428092) is the preceding survey cited in the Handbook; [Hug–Schneider, 2024, Notes to §8.2](https://link.springer.com/book/10.1007/978-3-031-54104-9) still specifies the Miles comparison and highlights the projection-body problem for \(i=d\). [Dyer–Füredi–McDiarmid, 1992](https://doi.org/10.1002/rsa.3240030107) established a sharp expected-volume threshold for one hull of independent cube vertices; a single hull is also the local ingredient in (3). Here the sharp product threshold concerns simultaneous success in many factors with multinomial occupancies; the converse uses missing corner volume uniformly over all laws, not just random sign vertices. Targeted searches for the old hyperplane problem, crosspolytope extremizers and growing-order/product versions did not find these statements. There is no claim to determine the exact maximizer for general \(d,i\).
