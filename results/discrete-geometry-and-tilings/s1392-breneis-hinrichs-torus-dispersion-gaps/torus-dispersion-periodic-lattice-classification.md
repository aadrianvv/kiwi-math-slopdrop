# Periodic lattice dispersion: a two-dimensional equality classification and a three-dimensional gap

Write \(D(P)\) for the largest empty axis-parallel periodic box volume for a finite set on a unit torus. We take the supremum over products of open circular intervals of length strictly less than 1, which gives the usual dispersion because any boundary-touching full-length box can be slightly shrunk. A *periodic lattice set* here is a finite subgroup \(G\) of \(\mathbb T^d=\mathbb R^d/\mathbb Z^d\), or a translate. Its inverse image in \(\mathbb R^d\) is a lattice containing \(\mathbb Z^d\). This is not meant to classify cuts of arbitrary lattices with no such periodic closure.

**Theorem.**
1. In \(\mathbb T^2\) the finite periodic lattice sets of size \(n\ge2\) attaining \(D=2/n\) are, up to translations, coordinate reflections and coordinate interchange: the previously classified integration lattices (Fibonacci size or twice Fibonacci size), and full two-by-two pullbacks of ordinary Fibonacci lattices by \((x,y)\mapsto(2x,2y)\). The latter have size \(4F_j\), include the \(2\times2\) grid when \(F_j=1\), and for every size have two-to-one projection onto each coordinate. They are noncyclic and not equivalent to an integration lattice even under a torus group automorphism, up to translation.
2. In \(\mathbb T^3\) every periodic lattice set with \(n\ge7\) satisfies
\[
                     nD(G)\ge {40}/{13}>3 .
\]
In fact none attain \(D=3/n\) for \(n>4\). This is a uniform asymptotic separation for periodic lattices, not a separation for arbitrary point sets. At \(n=4\) equality for periodic lattice sets occurs exactly when all three coordinate projections are injective.

**Priority and scope.** [Breneis–Hinrichs, 2019 preprint, §4 final sentence](https://arxiv.org/pdf/1905.03856#page=8), [published 2020, §6.4](https://doi.org/10.1515/9783110652581-006), explicitly leave open arbitrarily large optimal lattice point sets not torus equivalent to an integration lattice. They define the latter in dimension two as \((k/n,kq/n\bmod1)\), and their Theorem 3 classifies those. Their own alternative optimal examples are perturbed parity cosets and are neither integration lattices nor lattice point sets; they do not give the two-by-two lattice pullbacks. Their Theorem 11 excludes three-dimensional *integration lattices* at equality for \(n>4\) by adjacent gaps. We use that same box principle but give a quantitative gap and include arbitrary finite periodic lattice sets. Targeted recent searches did not find the exact noncyclic family/classification or the uniform all-lattice gap. No claim about the full optimum \(nD\) over unrestricted point sets.

## 1. Pullback identity and the planar classification

For positive integers \(k_1,\ldots,k_d\) let \(\Phi(x)=(k_i x_i)_{i=1}^d\bmod1\). For any nonempty finite \(P\subset\mathbb T^d\),
\[
 D(\Phi^{-1}P)=
 \max_{\varnothing\ne J\subseteq[d]}
       \frac{D(\operatorname{pr}_J P)}{\prod_{j\in J}k_j}.        \tag{1}
\]
Indeed, perturb empty-box side lengths below any equality \(k_i \ell_i=1\). The image of an open side of length \(\ell_i\) is a circular interval of length \(k_i\ell_i\) if \(k_i\ell_i<1\), and all of \(\mathbb T\) if \(k_i\ell_i>1\). Thus the coordinates in the first category form a nonempty set \(J\), and the projected image box must avoid \(\operatorname{pr}_J P\). This gives the upper bound as all other input lengths are at most 1. Conversely, take a single inverse branch of any empty projected box in \(J\), and input lengths tending to 1 in the other coordinates. No inverse-image point then occurs, independently of the seam. This proves (1).

A finite subgroup \(G\) of order \(n\) projects on coordinate \(i\) to an equidistant cyclic group of order \(n/b_i\), with fibers of size \(b_i\mid n\). An empty strip in that coordinate gives \(nD(G)\ge b_i\). For planar equality, \(b_i\in\{1,2\}\). If either \(b_i=1\), then \(G\) is cyclic and has an integration-lattice parameterization by the injective coordinate, so Breneis–Hinrichs's Theorem 3 applies.

If both \(b_i=2\), the kernels of the two coordinate projections contain respectively \((0,1/2)\) and \((1/2,0)\). Thus \(4\mid n\), and for \(\Phi=(2x,2y)\), \(G=\Phi^{-1}(P)\) with \(|P|=n/4=m\). This quotient group \(P\) has injective coordinate projections: each order-\(n/2\) original projection is doubled to order \(n/4\). Therefore \(P\) is an integration lattice with coprime generator, or the one-point group if \(m=1\). Its one-dimensional projected dispersions are both \(1/m\), so (1) gives
\[
                         D(G)=\max\{D(P)/4,\ 1/(2m)\}.
\]
For \(m\ge2\) equality \(D(G)=2/n=1/(2m)\) is equivalent, by the universal planar lower bound, to \(D(P)=2/m\). The coprime case of Breneis–Hinrichs's Theorem 3 gives exactly a Fibonacci lattice (the twice-Fibonacci generator in that theorem has a common factor two with its order). For \(m=1\) the formula gives \(D(G)=1/2\) directly. Conversely every stated pullback attains equality by the same formula. The pullback contains \((\mathbb Z/2)^2\) and so is not cyclic, whereas the author's integration lattice is cyclic. This proves part 1.

## 2. Three-dimensional lattices with a repeated projection

If \(b_i\ge2\) and there are at least two distinct columns in coordinate \(i\), use a circular slab containing exactly one \(i\)-column in its interior, of width tending to \(2b_i/n\) from below; the immediate predecessor and successor serve as its two limiting boundaries. In the \(n/b_i=2\) case they are the same torus column and the width tends to 1. The selected column is a set of \(b_i\) distinct points in the two remaining coordinates. Its planar periodic dispersion is at least \(2/b_i\), so taking the product of its avoiding rectangle with the slab gives
\[
                                  nD(G)\ge4.                    \tag{2}
\]
If there is only one column, an empty slab of width tending to 1 already gives \(D(G)=1\). This settles every repeated-projection case needed in the theorem. The one-column-with-large-gap argument is a geometric restriction on whole periodic lattice sets, not just on rank-one integration parameters.

## 3. Three-dimensional lattices with injective projections

If all projections are injective, the group is cyclic with generator \((1/n,q/n,s/n)\) and \(q,s\) coprime to \(n\). Reflect the second coordinate so its normalized step is \(0<r\le1/2\). For \(k<n\), take an \(x\)-slab containing \(k\) consecutive indices and width tending to \((k+1)/n\). Its \(y\)-coordinates are a translate of \(\{0,r,\ldots,(k-1)r\}\bmod1\), pairwise distinct. If \(M_k(r)\) denotes the largest sum of two adjacent circular gaps of these \(k\) values, a \(y\)-interval with limiting length \(M_k(r)\) has exactly one of these values in its interior. That remaining point can be avoided by a \(z\)-interval of length tending to 1. Hence
\[
                           nD(G)\ge (k+1)M_k(r).                \tag{3}
\]
This uses only an actual pair of adjacent gaps, not the possibly nonadjacent two largest gaps. For \(n\ge7\) all \(k=3,4,5,6\) are available, with the same seam convention when \(k=n-1\).

For \(k=3\) the gaps are \(r,r,1-2r\), so \(M_3=\max(2r,1-r)\). The following gap pairs give sufficient bounds; interval endpoints at which a small denominator would cause coincidences are either excluded by \(k<n\) and coprimality or can be read as limiting inequalities.

* If \(0<r\le 1/5\), \(4M_3\ge16/5\).
* If \(1/5\le r\le1/4\), the six circular values, read from zero, are \(0,5r-1,r,2r,3r,4r\). There are two consecutive gaps \(r\), so \(7M_6\ge14r\). Together with \(4M_3\ge4-4r\), the maximum is at least \(28/9\).
* If \(1/4\le r\le1/3\), the five values are \(0,4r-1,r,2r,3r\), giving \(6M_5\ge12r\). The six values are \(0,4r-1,r,5r-1,2r,3r\); the gap \(r\) from \(2r\) to \(3r\) and the next gap \(1-3r\) give \(7M_6\ge7-14r\). The maximum is at least \(42/13\).
* If \(1/3\le r\le1/2\), the four values are \(0,3r-1,r,2r\), giving adjacent gaps \(1-2r,r\), so \(5M_4\ge5-5r\). Also \(4M_3\ge8r\). Their maximum is at least \(40/13\).

Combining these estimates with (2) proves the uniform gap. For \(n=5\) the injective case has \(r=1/5\) or \(2/5\) and already \(4M_3>3\); for \(n=6\) it has \(r=1/6\) and again \(4M_3>3\). For \(n=4\) injective projections are equidistant, so any coordinate interval of length greater than \(3/4\) contains at least three of the four labels. A box of volume greater than \(3/4\) has three such sides, so excludes at most one label per coordinate and cannot be empty. The general \(3/n\) lower bound (or a slab with two interior labels, one removable by each remaining axis seam) gives equality. With any repeated projection at \(n=4\), (2) or the one-column case prevents equality. This completes part 2.