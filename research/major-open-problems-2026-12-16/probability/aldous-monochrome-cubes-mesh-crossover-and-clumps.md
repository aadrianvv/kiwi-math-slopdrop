# Aldous H10–H17: the mesh crossover and clumps of monochrome cubes

[Aldous, *Probability Approximations via the Poisson Clumping Heuristic* (1989), H10 p. 161 and H17 p. 165](https://www.stat.berkeley.edu/users/aldous/Book2/book.pdf#page=171) asks for the largest all-red square in an i.i.d. colored lattice, estimates it in the regime where adjacent empty placements seldom occur, and notes that as the red probability tends to one it should approach the continuous square problem H4. [Koutras–Papadopoulos–Papastavridis (1993), Theorem 1](https://www.aua.gr/gpapadopoulos/files/rel-2-dim.pdf#page=2) already give a raw-count Poisson estimate for exactly the planar event, also known as consecutive-square system reliability; [Fu–Koutras (1994), §2](https://www.ism.ac.jp/editsec/aism/pdf/046_1_0179.pdf#page=2) give related bounds. [Barbour–Chryssaphinou–Roos (1996), §4](https://user.math.uzh.ch/barbour/pub/Barbour/BChrysRoos_nrl.pdf#page=12) give compound-Poisson reliability approximations on the same square grid, whose small-neighborhood bounds of order \(q^{2k-1}\) do not supply a vanishing error when \(q^k\) has a positive limit. [Janson (1987)](https://doi.org/10.1214/aop/1176992269) already gives the continuum maximal-spacing endpoint. The scope here is a uniform **lattice** interpolation through both strongly and moderately clumped regimes, including the actual asymptotic rectangular clumps with explicit location and size marks. Neither the bare fixed-density approximation nor the continuum Gumbel law is claimed as new.

## 1. Uniform lattice law

In \(\{1,\ldots,n\}^d\), \(d\ge2\) fixed, color sites red independently with probability \(q=q_n\in(0,1)\). Let \(M_n\) be the largest side of an axis-parallel all-red lattice cube, taking side zero if none exists. For a test side \(1\le k=k_n<n\), write
\[
 u=-\log q,\quad p=1-q,\quad y=uk^d,\quad A=uk^{d-1},\quad b=1-e^{-A},\quad
 \lambda=(n-k)^d e^{-y} b^d .
\]
Whenever \(k/n\to0\), \(y\to\infty\), and \(nb\to\infty\),
\[
 \Pr(M_n<k)-e^{-\lambda}\longrightarrow0. \tag{1}
\]
If \(\lambda\to\lambda_0<\infty\), the number of the interior anchors defined below is asymptotically Poisson with mean \(\lambda_0\), and at \(\lambda_0>0\) the rescaled anchor locations have a uniform Poisson process limit.

View a nonred site as a hole. An anchor is a clean \(k\)-cube whose predecessor plate in every coordinate has a hole, except no condition is imposed if that coordinate of its start is \(1\). The predecessor plate in direction \(i\) has coordinate \(x_i-1\), and all other coordinates in their original \(k\) intervals. These \(d\) plates are disjoint from one another and the cube. Every nonempty connected component of the start sites of clean cubes, using single-coordinate unit edges, has an anchor: minimize the sum of coordinates in that component. Conversely an anchor is a clean cube. The \((n-k)^d\) interior starts have anchor probability \(\psi=e^{-y}b^d\). The expected number of anchors on the lower boundary is exactly
\[
 \lambda\left[\left(1+\frac1{(n-k)b}\right)^d-1\right]. \tag{2}
\]
This follows by summing separately over the set of missing predecessor plates. In particular boundary anchors contribute \(o(1)\) when \(\lambda\) stays bounded.

For two interior starts at displacement \(h\ne0\), their test supports are disjoint if any \(|h_i|>k\). Otherwise put \(r=\#\{i:h_i\ne0\}\) and \(\ell=\sum_i|h_i|\). The union of the two empty cubes has cardinality at least \(k^d+k^{d-1}\ell/d\), since the overlap fraction is \(\prod_i(1-|h_i|/k)\). For each axis take the outer predecessor plate, the one at the lower of the two prescribed start coordinates (choose either if tied). The \(d\) chosen plates are disjoint, outside the two cubes, and disjoint from all other required nonchosen plates for the nonzero coordinates. Indeed the outer plate lies below the minimum coordinate of the two starts, whereas a different-axis plate of either cube requires that coordinate to be in its cube interval. Same-cube plates are disjoint already. Thus these \(d\) outer tests supply exactly the independent factor \(b^d\).

For each of the \(r\) nonzero coordinates keep the other, inward plate, discarding the redundant condition on the nonchosen plate in tied coordinates. That inward plate is at a coordinate within the other cube's interval, including when \(|h_i|=k\); the number of its sites outside the other cube is at most \(k^{d-2}\ell\), by a union bound over the shifts of its \(d-1\) other coordinate intervals. Intersections of two such surviving plates of different axes have size at most \(k^{d-2}\); there are no triple intersections because the predecessor plates of a single cube are disjoint. Pick one hole witness for each inward plate. Coincident choices produce a matching of pairs; a matching of \(j\) pairs gives \(r-j\) distinct witnesses. Counting possible distinct sites for a fixed matching, and using independent hole probability \(p\) conditional on the empty union, gives
\[
 \Pr(\text{both anchors})\le C_d\psi e^{-A\ell/d}
   \sum_{j=0}^{\lfloor r/2\rfloor}
     (p k^{d-2}\ell)^{r-2j}(p k^{d-2})^j. \tag{3}
\]
The bound does not require the occupation probabilities in the display to be at most one. Since \(p\le u\), \(p k^{d-2}\le A/k\). With the \(r\) nonzero absolute shifts summed from \(1\) to \(k\) (or enlarged to infinity), the elementary bounds \(\sum_{a\ge1}a^m e^{-Aa/d}\le C_{d,m}A^{-m-1}\), valid for all \(A>0\), show that a term with \(j\) pairs sums, after factoring out \(\psi\), to at most
\[
 C_d(A/k)^{r-j}A^{-(2r-2j)}=C_d y^{-(r-j)}.
\]
For \(y\ge1\) the sum over all relative displacements is therefore at most \(C_d\psi/y\).

Apply the local-dependence Poisson bound of [Arratia–Goldstein–Gordon (1989), Theorem 1](https://doi.org/10.1214/aop/1176991491). For the interior anchor count the independent-product term is at most \(C_d\lambda^2(k+1)^d/(n-k)^d\); the joint-neighbor term is at most \(C_d\lambda/y\) by (3), and there is no distant term. This gives (1) and the interior count limit for bounded \(\lambda\), using (2). For \(\lambda\to\infty\), the variance of the count is at most \(\lambda+C_d\lambda/y\) by independence away from neighboring starts, so a zero count has probability \(o(1)\). This proves (1) along all sequences (or split any subsequence according to boundedness of \(\lambda\)). The same estimates after independent sitewise thinning with retention probability depending on the rescaled position give the asserted location process by the Laplace functional.

## 2. Three sharp maximum laws

In the following \(v_n=d\log n\). The side inequalities are kept strict so the integer phases in (1) are not shifted.

* **Vanishing mesh.** If \(n^d u\to\infty\) and \(u v_n^{\,d-1}\to0\), put \(L_n=\log(n^d u)\). Then
\[
 u M_n^d-L_n-(d-1)\log L_n \ \Rightarrow\ G,\qquad
 \Pr(G\le x)=\exp(-e^{-x}).
\]
Indeed for \(y=L_n+(d-1)\log L_n+x+o(1)\) one has \(A=u^{1/d}y^{(d-1)/d}\to0\) and \(n^d e^{-y} b^d\sim n^d u\, y^{d-1}e^{-y}\to e^{-x}\). Rounding changes \(y\) by \(o(1)\), since the local derivative of \(uk^d\) is \(dA\). Also \(k/n\to0\) and \(nb\sim (n^d u)^{1/d}y^{(d-1)/d}\to\infty\), so (1) applies.

* **Finite mesh.** If \(u v_n^{\,d-1}\to a^d\) with \(0<a<\infty\), put \(y_n^*=v_n+d\log(1-e^{-a})\) and \(r_n=(y_n^*/u)^{1/d}\). Along subsequences with \(\{r_n\}\to\vartheta\in[0,1]\), for every integer \(j\),
\[
 \Pr\big(M_n-\lfloor r_n\rfloor<j\big)\ \longrightarrow\
 \exp\big\{-\exp[-da(j-\vartheta)]\big\}.
\]
At test \(k=\lfloor r_n\rfloor+j\), \(A\to a\) and \(uk^d-y_n^*\to da(j-\vartheta)\). Here \(k\) is of order \(\log n\), so the remaining hypotheses of (1) hold.

* **Coarse mesh.** If \(u v_n^{\,d-1}\to\infty\) and \(u=o(v_n)\), take \(r_n=(v_n/u)^{1/d}\) and a nearest integer \(m_n\) to \(r_n\). Then \(M_n\in\{m_n-1,m_n\}\) with probability tending to one and
\[
 \Pr(M_n=m_n-1)=\exp\{-\exp[-(u m_n^d-v_n)]\}+o(1).
\]
In fact \(r_n\to\infty\), \(u r_n^{d-1}\to\infty\), and \(r_n=o(n)\). At \(k=m_n\pm1\), the difference \(uk^d-v_n\) goes to \(\pm\infty\); the two tests and the probability split follow from (1), since \(b\to1\). This includes fixed \(0<q<1\). If the red probability is so small that the relevant sides are bounded, (1) itself still applies to those sides whenever its listed hypotheses hold; no growing-side approximation is used there.

## 3. Exact limiting clump geometry

Assume the hypotheses of (1) and \(\lambda\to\lambda_0\in(0,\infty)\). If \(A\to a\in(0,\infty)\), the actual components of clean starts have a marked Poisson limit: their anchors rescaled by \(n\) have intensity \(\lambda_0\) times uniform measure, and their rectangles of starts have independent integer side increments \(G_i\) with \(\Pr(G_i\ge j)=e^{-aj}\) for \(j\ge0\), so the cardinality mark is \(\prod_i(G_i+1)\). If \(A\to0\), the increments multiplied by \(A\) converge to independent rate-one exponentials, and \(A^d\) times the number of starts in a component converges to their product. If \(A\to\infty\), all components are singletons with probability tending to one. In all three cases these are independent marks of the limiting Poisson anchors, and summing the associated size marks gives the corresponding compound-Poisson law for the total number of clean starts (multiply it by \(A^d\) in the \(A\to0\) case).

Here is the finite-box localization proving this. First suppose \(A\) stays bounded, so \(k\to\infty\). Set \(w=\lceil y^{1/4}/A\rceil\); then \(w/k\to0\), \(Aw\to\infty\), and \(p k^{d-2}w^2\to0\) since it is at most \(C(y^{-1/2}+A/k)\). For an interior anchor whose forward \(w\) layers are available, condition on the empty cube and its \(d\) occupied predecessor plates. For each axis, look at its first \(w\) forward plates of size \(k^{d-1}\), always keeping the other coordinates in the original intervals. These collections are mutually disjoint and independent of the anchor tests. Let \(G_i\) be the number of initial empty plates, truncated at \(w\). Its conditional tail at \(0\le j\le w\) is \(\exp(-Aj)\) independently for all axes; the probability of any truncation is at most \(d e^{-Aw}\).

In its predecessor plate and its first occupied forward plate before truncation, require a hole in the central part of the plate, meaning all other coordinates are at least \(w\) from both ends of their original intervals. Given an occupied plate, a uniformly chosen hole in it has the uniform site distribution by exchangeability; this also holds for the first occupied forward plate after any specified run of empty ones. Thus the failure probability is \(O_d(w/k)\). Require also no holes among sites that have at least two coordinates beyond their original forward faces in the cube enlarged by \(w\). There are \(O_d(k^{d-2}w^2)\) such corner sites; they involve none of the anchor conditions or one-axis forward plates. Their failure probability is \(O_d(p k^{d-2}w^2)\).

On these events, all shifts \(0\le z_i\le G_i\) are clean: every site of the shifted cube is in the original cube, an empty forward plate, or one of the checked corners. Every single-step shift out of this rectangle is blocked. On the lower side it meets a predecessor core hole; on the upper side it meets a first occupied forward plate core hole. The core margins ensure the same witness persists through every displacement of the other coordinates within the rectangle. Hence the rectangle is the entire nearest-neighbor component, with exactly one anchor. The error is uniform conditional \(o(1)\) per interior anchor. By (2) boundary anchors vanish in probability, and starts within \(w\) of the upper margin have expected anchor count \(O_d(\lambda w/(n-k))=o(1)\). Since every component has an anchor, with probability tending to one all components are accounted for. If \(A\to\infty\), the same conclusion with singleton components follows directly: conditional on an anchor, each forward neighboring cube is clean with probability \(e^{-A}\) if that neighbor exists, while backward neighbors are absent or blocked by definition. This also covers bounded \(k\).

Finally use the truncated plate marks (or deterministic zeros if \(A\to\infty\)) on eligible anchors. Their tests are supported in a bounding cube of side \(k+w+1\), or \(k+1\) in the singleton case. For pairs whose original anchor supports overlap, (3) bounds the thinned joint probability; pairs whose enlarged supports overlap but whose original supports are disjoint have joint probability at most \(\psi^2\), since retention can only remove anchors. The latter contribution is \(O_d(\lambda^2(k+w+1)^d/(n-k)^d)=o(1)\); the independent-product term has the same bound. For a nonnegative bounded continuous compactly supported test \(f\) of position and appropriately scaled mark, independently retain each observed mark with probability \(1-e^{-f}\). The probability of no retained marks is its Laplace functional. The same Poisson bound gives this probability as \(\exp(-\text{mean retained count})+o(1)\); the mean converges by the explicit independent geometric mark law and Riemann sums over locations. This proves the marked-Poisson limit. The conditional localization errors already shown transfer it to actual components. The total anchor count and the conditional mark laws are tight, so summing the product marks yields the stated compound-Poisson limits as well.
