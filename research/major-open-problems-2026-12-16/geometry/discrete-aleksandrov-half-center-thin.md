# Nonintegral-center discrete Aleksandrov uniqueness from one narrow direction

17 December 2026. Independent proof draft, same project as the integral-center width-two theorem and the large-dilate theorem. The one-direction conclusion here is stronger than the \(d-1\) independent directions used in the integral-center theorem, but assumes a different center class.

**Theorem.** Fix \(d\ge2\). Let \(A\subset\mathbb Z^d\) be a full-dimensional centrally symmetric convex lattice set whose center \(c\) is not integral. Suppose some primitive integer linear functional \(\ell\) gives \(A\) lattice width 1 or 2. Then \(A\) is determined up to lattice translation by its lattice hyperplane projection counts among all full-dimensional centrally symmetric convex lattice sets \(B\subset\mathbb Z^d\), with no narrowness assumed for \(B\). Moreover at a nonintegral center, the width-one and width-two directions are themselves determined by these data. A separate sufficient condition, with no width hypothesis, is that \(2(v-c)\) be primitive for every vertex \(v\) of \(\operatorname{conv}(A)\).

## 1. Odd primitive covariograms

For a primitive \(u\), let \(g_S(u)=|S\cap(S+u)|=|S|-|\pi_u S|\) for any convex lattice set \(S\); this is the standard identity from counting consecutive runs on the parallel lattice lines. The maximum projection count equals \(|S|\) because \(d\ge2\) and a lattice direction can avoid the finite list of actual difference lines. Thus \(g_S\) on all primitive vectors and \(|S|\) are known from the data.

For a centrally symmetric lattice set \(S\) with center \(c_S\), \(2c_S\in\mathbb Z^d\) from reflection of any lattice point. The involution \(x\mapsto 2c_S+u-x\) on \(S\cap(S+u)\) has unique possible fixed point \(c_S+u/2\). Accordingly \(g_S(u)\) is odd exactly when \(c_S\pm u/2\) both belong to \(S\); in that event \(u\equiv2c_S\pmod{2\mathbb Z^d}\). For nonintegral \(c_S\) there is always a primitive \(u\) with odd \(g_S(u)\): take any \(x\in S\), set \(m=\operatorname{content}(2(x-c_S))\), and use \(u=2(x-c_S)/m\). The content is odd because the vector has an odd coordinate, so \(u\equiv2c_S\pmod2\) and \(c_S\pm u/2\) are both lattice points on the antipodal segment in \(\operatorname{conv}(S)\). Hence any competitor has the same center class and may be lattice-translated to the same \(c\). The vertex criterion in the theorem follows at once: each vertex of \(A\) lies in \(B\) by odd \(g\) at its primitive antipodal difference, and then saturation and equal cardinality give equality.

## 2. Detecting the narrow slab without assuming it for the competitor

Work in centered coordinates \(C=B-c\subset\mathbb Z^d-c\). This affine lattice coset is invariant under negation, and the sum of two centered points is an integer difference vector from \(B\). From the data, no primitive chord vector may have positive \(\ell\)-value larger than the given width \(k\in\{1,2\}\) of \(A\). For every \(v\in C\) the integer vector \(2v\) has an odd coordinate. Put \(m=\operatorname{content}(2v)\) and \(w=v/m\). The points \(\pm w\) lie in the centered affine lattice coset, since \(2w\equiv2v\equiv2c\pmod2\), and in \(C\) by saturation of the antipodal segment. In particular \(2w\) is a primitive chord, so \(|2\ell(w)|\le k\). The positive integer \(m\) is odd.

If \(k=2\), then \(\ell(c)\) is integral (the maximal and minimal ordinary heights of \(A\) are integers with difference 2). Hence every centered height is integral, and any positive-height point \(v\) has \(\ell(v)=m\) for the above odd \(m\) and \(\ell(w)=1\). If a point exceeds height 1 it thus gives \(3w\in C\) with \(\ell(w)=1\). Choose a point linearly independent of \(w\), take its centered primitive radial representative \(q\) as above, and orient it so that \(\ell(q)=0\) or \(1\). If \(\ell(q)=0\), the integer sum \(3w+q\) has height 3, and \(2(3w+q)\equiv 2q\not\equiv0\pmod3\) since \(2q\) is primitive. It is therefore a forbidden primitive height-three chord. If \(\ell(q)=1\), let \(r\) be the primitive representative of the nonzero integer vector \(q-w\). By saturation along \([w,q]\), \(w+r\in C\). Now \(3w+(w+r)=4w+r\) has height 4 and is not divisible by 2 (because \(4w\) is even and \(r\) primitive), so it is again a forbidden primitive chord. Thus the largest centered height is 1, using full dimension for positivity.

If \(k=1\), then \(\ell(c)\) is half-integral nonintegral, hence all centered heights are half-odd-integers. The bound on primitive height forces the centered radial representatives, after orientation, all to have height \(1/2\). If a point exceeds that level it gives \(3w\in C\) with \(\ell(w)=1/2\) by odd content. Choose independent \(q\) with \(\ell(q)=1/2\), and find the horizontal primitive \(r\) with \(w+r\in[w,q]\cap C\) as in the preceding case. Then \(4w+r\) is a forbidden primitive height-two chord. The maximum is thus \(1/2\). Interchanging \(A,B\) establishes detectability of both types of directions.

## 3. Recovering the lattice set from one narrow direction

For width 1 every point \(x\) of either set has \(|\ell(2(x-c))|=1\), so its antipodal difference is primitive. Section 1 recovers every point by odd \(g\).

For width 2, the same argument recovers every point with centered height \(\pm1\): the content of its antipodal difference is odd since \(c\) is nonintegral, and divides its absolute height 2, so is one. In particular the two sets have the same nonempty top slice. The central slice is recovered by a full convolution observed at height one, as follows. Split the integer lattice in a basis in which the last coordinate is \(\ell\). Write \(c=(c',c_h)\) there, with \(c_h\) integral in the width-two case. For \(X=A,B\) write
\[
F_X(z,t)=\sum_{(x,k)\in X}z^x t^{k-c_h}
      =F_{X,-}(z)t^{-1}+F_{X,0}(z)+F_{X,+}(z)t,
\]
where \(x\in\mathbb Z^{d-1}\) and all Laurent exponents are integral. Central symmetry means that for an integer transverse vector \(a\),
\[
g_X((a,1))=[z^{2c'+a}t^1]F_X(z,t)^2.
\]
Indeed each contribution is an ordered pair of \(X\)-points summing to \(2c+(a,1)\), obtained by reflecting the second point of an ordered difference pair. All tested vectors \((a,1)\) are primitive, and \(2c'\) is integral, so equality of observed values gives equality of the whole \(t^1\) coefficient. That coefficient is \(2F_{X,+}F_{X,0}\). The common nonzero top factor cancels in the Laurent integral domain, giving equality of the central slices and hence of the sets.

## 4. Scope

This gives a partial positive answer to Gardner–Gronchi–Zong Problem 5.3 (2005), printed p. 405, https://link.springer.com/content/pdf/10.1007/s00454-005-1169-z.pdf#page=15 , which permits centrally symmetric sets with nonintegral center. The familiar 11-point planar counterexamples have integral center. Renyu Zhang's and Huan Xiong's thin-planar comparisons are stated for origin-symmetric sets, https://rphilipzhang.github.io/rphilipzhang/Projection.pdf and DOI 10.1007/s10114-013-1354-6, respectively; this is not a recapitulation of them. No unrestricted reconstruction of arbitrary width is claimed.
