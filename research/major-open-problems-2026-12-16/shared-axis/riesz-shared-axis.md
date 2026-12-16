# A nonpeelable seven-dimensional test body with an exponential Riesz basis

Let \(e_i\), \(f_j\) and \(g\) denote the unit directions of the three x, three y and one t coordinates in \(\mathbb R^7\). Define
\[
 \begin{split}
 P_m&=\{z\in\mathbb R^m:|z_i|+|z_j|\le1\quad(i\ne j)\},\\
 Q&=P_4\cap\{\|z\|_\infty\le3/4,\ \|z\|_1\le3/2\},\\
 X&=P_3,\qquad D=P_3\cap\{\|y\|_\infty\le3/4\},\\
 h(x)&=1-\|x\|_\infty,\qquad
 k(y)=\min(3/4,1-\|y\|_\infty,3/2-\|y\|_1).
 \end{split}
\]
For every irrational \(\tau>0\) take
\[
 K=\{(x,y,t):x\in X,\ y\in D,\ |t|\le h(x)+\tau k(y)\}.
\]
Equivalently K is the Minkowski sum of \(P_4\) in the \((x,t)\) coordinates and the vertically scaled \(Q_\tau\) in the \((y,t)\) coordinates, with the t-axis **shared**. The shadow of Q is D since summing the three pair inequalities gives \(\|y\|_1\le3/2\).

**Claims.** K and all its facets are centrally symmetric. K has no nonzero segment summand and does not multitile by any lattice. Nevertheless it has an exponential Riesz basis. It admits no simple-quasicrystal exponential Riesz basis in the Grepstad–Lev sense, by the [companion necessity theorem](../simple-spectrum/riesz-simple-full.md) for simple spectra. The lattice obstruction is independent of that theorem. A [separate argument](riesz-shared-translates.md) rules out arbitrary translative multitiling; it is not used for the positive basis construction or simple-spectrum obstruction.

## 1. Positive inputs and faces

For \(P_4\) the facet \(z_1+z_2=1\), in coordinates \(u=z_1-1/2,\ p=z_3,\ q=z_4\), is
\[
 O=\{|u|+|p|\le1/2,\ |u|+|q|\le1/2,\ |p|,|q|\le1/2\}.
\]
Indeed the two leading coordinates are nonnegative and \(z_2=1/2-u\); the pair bound on p,q is redundant. This is the double pyramid over a square, with triangular facets in the directions \(\pm u\pm p,\pm u\pm q\), spanning the full dual space. In Q the analogous facet is
\[
 C=\{|u|\le1/4,\ |u|+|p|\le1/2,\ |u|+|q|\le1/2,\ |p|+|q|\le1/2\}.
\]
Its facets in those same eight directions remain triangles: for example \(u+p=1/2\) gives \(0\le u\le1/4,\ |q|\le u\). Its other six facets are quadrilaterals. Both O and C are centrally symmetric. The axial Q facet \(z_1=3/4\) is the box \([-1/4,1/4]^3\). At \(\sum_i z_i=3/2\), all coordinates are nonnegative, and \(1/2\le z_i+z_j\le1\). Conversely those pair bounds with the prescribed sum imply \(0\le z_i\le3/4\), by adding the three pair sums involving i. Opposite pairs are complementary, so three independent pair sums vary in a box. This facet too is centrally symmetric. Signs and permutations exhaust all defining inequalities. All centers are rational.

The facets of D are centrally symmetric: axial sections are squares, and on \(y_1+y_2=1\) one obtains \(|y_1-1/2|\le1/4,\ |y_3|\le1/2-|y_1-1/2|\). For X omit the axial cuts. These observations also verify all vertical facets of K: on an X pair facet the height h is unchanged under reflection in its center; on an axial D facet k is unchanged, and on a D pair facet both \(\|y\|_\infty\) and \(\|y\|_1\) are unchanged under the same reflection. In the axial case the reflection negates the two free coordinates. All other facet candidates of K come by choosing a sign of t, an active affine expression of h and one of \(\tau k\). Their equality sets are direct sums of a \(P_4\) facet of type O and a \(Q_\tau\) facet from the list above: neither tangent space contains the vertical direction, so the sum map is injective on the product. They are genuine six-dimensional centrally symmetric facets.

Here are the exact positive inputs. Each of Q,D has opposite facets translated by rational vectors. Choose a sufficiently fine full-rank grid L containing all of those vectors. The distributional gradient of the periodization of its indicator is zero: opposite oriented facet measures cancel after summing over L. The periodization is therefore constant a.e., a positive integer m. This yields a lattice-multitile Riesz basis as in [Grepstad–Lev](https://arxiv.org/abs/1212.4679). Directly, the finite list of possible m-element lift sets in a fundamental cell has a simultaneous Vandermonde basis: choose a character \(e^{2\pi i\xi\cdot a}\) separating all possible lift vectors \(a\in L\), and use frequencies \(L^*+j\xi\), \(0\le j<m\). The character matrices on fibres are invertible from a finite list and the scalar phases on the cell are unimodular; Fourier series on the cell prove the assertion. The invertible vertical scaling carries the basis of Q to one of \(Q_\tau\) by the inverse transpose.

Finally, over \(x_0\in[-1/2,1/2)^3\) the two lifts of X modulo \(\mathbb Z^3\) are almost everywhere \(x_0\) and \(x_1=x_0-\operatorname{sgn}((x_0)_i)e_i\), with i the unique largest absolute coordinate. Indeed only one coordinate can exceed \(1/2\) in magnitude, and the pair bounds select precisely this correction. Their heights are \(a=1-\|x_0\|_\infty,\ b=\|x_0\|_\infty\), with \(a+b=1\); the parity character distinguishes the lifts. The paired-width interpolation lemma in [the companion proof](riesz-pairing.md) now gives the claimed Riesz basis from the two verified inputs for \(Q_\tau,D\).

## 2. No segment summand

Neither \(P_4\) nor Q has a segment summand: each edge belongs to a triangular two-face. This is immediate from O for \(P_4\). In Q all edges lie on a pair facet: the facets other than pair facets are boxes, and every edge in either box description above is on a pair equality (on the sum facet a lower pair equality means an upper equality on the complementary pair). Every edge of C belongs to one of the eight displayed triangles: the six other facets, \(\pm u=1/4\) and \(\pm p\pm q=1/2\), have no common edge with one another by the defining bounds. A nonzero segment summand would give an exposed edge in its direction, by exposing generically perpendicular to it. Every containing two-face would itself have that segment as a summand, impossible for a triangle.

Adding a vertical segment cannot create a segment summand in a different direction w. Indeed if a polytope \(A+[0,g']\), \(g'\parallel g\), admits \([0,w]\) as a summand, every exposed face of A with normal \(n\perp w,\ n\cdot g\ne0\) contains a translate of \([0,w]\). For \(w\not\parallel g\), take limits to get this for all \(n\perp w\). Equivalently \(h_A-\max(0,n\cdot w)\) is convex as a function of n: along a line crossing \(w^\perp\), the jump of the directional derivative of \(h_A\) is the width of the contact face in the line direction, at least the jump of the subtracted term. Elsewhere convexity is immediate. This positively homogeneous piecewise-linear function is a support function, contradicting nonpeelability of A. Projecting K on each of \((x,t)\), \((y,t)\) thus forces any segment summand to be vertical. But \(x=(1,0,0)\), \(y=(1/2,1/2,1/2)\) give a zero-length vertical fibre, excluding that as well.

## 3. Opposite-facet periods and unavoidable directions

Consider either of the following groups:
* a full-rank lattice \(\Gamma\) in \(\mathbb R^7\);
* \(\Gamma=A(\mathbb Z^7+\mathbb Z\alpha)\) for a real invertible A with \(1,\alpha_1,\ldots,\alpha_7\) rationally independent.

In each case \(\Gamma\cap U\) is discrete for every proper real vector subspace U and has rational rank at most \(\dim U\). For the second case this follows because any \(r\le7\) rationally independent elements are real-linearly independent. Pull back by A and write the columns \(z_i+n_i\alpha\). If the n row is nonzero, change basis rationally to leave a single column \(z+\alpha\) and \(r-1\) independent rational columns. A real dependency would put \(z+\alpha\) in their proper rational span, impossible. If all n vanish the assertion is immediate. In particular \(\dim U+1\) rationally independent elements cannot be in U; the finitely generated group then meets U in a lattice in its real span.

We use the following necessary facet balance for either a lattice multitiling by \(\Gamma\) or an equidecomposition by finitely many polytopal pieces and \(\Gamma\)-translations to a parallelepiped spanned by vectors of \(\Gamma\). For each facet F with opposite translate \(F-v\), put \(U=\operatorname{dir}F\), \(L=\Gamma\cap U\). There is \(\gamma\in\Gamma\) such that
\[
 v-\gamma\in U,\qquad
 v-\gamma\text{ is a period of } \sigma_F*\delta_L,\qquad
 \delta_L=\sum_{\ell\in L}\delta_\ell .                                     \tag{1}
\]
Here \(\sigma_F\) denotes relative volume on F. For a lattice, take the distributional gradient of the tiling identity. Separate unoriented facet directions by mutual singularity, and then affine hyperplanes within this direction. The positive contribution on \(\operatorname{aff}F\) requires a translate of the opposite facet in that same plane, and the equality there is exactly (1).

For the dissection case do not periodize by a dense subgroup. Instead take the signed facet measure in this direction and collect its terms in each orbit of affine hyperplanes under \(\Gamma\). Move each such term to one representative plane by some allowed translation and periodize **within that plane by L only**. The result is independent of the choices, additive under dissections by cancellation of internal faces, and \(\Gamma\)-translation invariant. It vanishes on the given parallelepiped because each opposite pair has displacement in \(\Gamma\). Thus it vanishes on K, which again gives (1).

A period w of this periodization belongs to \(\operatorname{span}_{\mathbb Q} L + W\), where W is the connected vector part of its closed group of periods. In fact every integer multiple of w lies in \(F-F+L\), since the support is \(F+L\). The group of periods modulo W is discrete by the closed subgroup theorem for Euclidean spaces. Subtracting elements of L from the multiples puts their images in a bounded set, hence in a finite set. Subtraction of two equal images proves the assertion.

Every vector in W is tangent to each **non-centrally symmetric facet H of F**. To prove this, differentiate the periodized indicator in any such period direction w. The result is zero, and separating orientations as above, any H with \(w\) not tangent would have the same periodized measure as its opposite reflection in the center of F. Restrict to \(\operatorname{aff}H\) to see that H and a translate of its reflection have identical periodizations by \(L\cap\operatorname{dir}H\). Differentiating within that hyperplane shows that H and its reflection have the same oriented surface area measure: for each normal direction take the total signed face mass on the quotient by this discrete subgroup, or equivalently apply the preceding orbit-and-alignment operation to the face measures. Opposite directions appear with opposite signs, so reflection negates these signed totals; consequently each opposite pair agrees in area in H. Minkowski uniqueness implies central symmetry of H, a contradiction. For the present bodies one needs only H equal to a triangle times another polytope. A side of that triangle gives a facet of H with no parallel mate, immediately contradicting the signed equality without using uniqueness.

## 4. Rank contradiction

Apply (1) to the mixed facets exposed by
\[
 t+\sigma x_i+\tau\delta y_j=1+\tau,\qquad \sigma,\delta\in\{-1,1\}.
\]
They are linear images of \(O\times C\) in their affine spans. Every triangular facet of either factor gives a non-centrally symmetric facet of this product, since its projection is that triangle. Their conormals span the full dual by §1. Hence \(W=0\). Each opposite displacement therefore belongs to \(V=\operatorname{span}_{\mathbb Q}\Gamma\), giving
\[
 \sigma e_i+\delta f_j+(1+\tau)g \in V .
\]
These displacements are twice the facet centers from §1. Varying signs and indices gives all \(e_i,f_j,(1+\tau)g\in V\).

Now expose by \(t+x_i=1+3\tau/4\). The facet is O times the axial Q box. The triangular facets of O imply \(W\subseteq\mathbb R_y^3\); this box lies entirely in the y directions. Thus
\[
 e_i+(1+3\tau/2)g\in V+\mathbb R_y^3 .
\]
After subtracting \(e_i\), the vector in V on the right lies in the subspace \(U_0=\{x=0\}\). But \(V\cap U_0=\operatorname{span}_{\mathbb Q}(\Gamma\cap U_0)\) by clearing denominators and has rational rank at most four. It already contains the four independent vectors \(f_1,f_2,f_3,(1+\tau)g\). Hence \(1+3\tau/2\in\mathbb Q(1+\tau)\), impossible for irrational \(\tau\).

This disproves both alternatives of §3. Finally, if a simple-quasicrystal Riesz spectrum existed, [Grepstad–Lev’s normalization, §4](https://arxiv.org/pdf/1602.00495#page=9) and [the companion simple-spectrum necessity theorem](../simple-spectrum/riesz-simple-full.md) would make an invertible linear image of K a bounded remainder set for a totally irrational rotation. [Grepstad–Lev, Corollary 3 and §7.3](https://arxiv.org/pdf/1404.0165#page=37) then give a polytopal equidecomposition to a parallelepiped with generators and translations in \(\mathbb Z^7+\mathbb Z\alpha\). Pulling this back is exactly the excluded second alternative. The conclusion concerns simple quasicrystals with their injective, dense projection hypotheses and an interval window; the positive construction does not require any such spectrum.
