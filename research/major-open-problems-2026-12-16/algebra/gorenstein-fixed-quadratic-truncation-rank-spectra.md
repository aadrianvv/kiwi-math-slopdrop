# Fixed-truncation fibers of Gorenstein Hilbert functions: a rank-spectrum theorem

Proposed proof, 19 December 2026 UTC. This concerns fixed actual homogeneous annihilator spaces in low degrees, a stronger constraint than fixing their dimensions. It gives a barrier to extending two-entry Hilbert projections by a deformation within one truncated apolar ideal. It does **not** refute the ordinary Gorenstein Interval Conjecture.

**Theorem.** Let \(K\) be any field, and let \(A\) be a finite-dimensional commutative local Gorenstein \(K\)-algebra with residue field \(K\) and dimension \(m\). Define its multiplication rank set
\[
 {\cal R}(A)=\{\operatorname{rank}_K(a\cdot -:A\to A):0\ne a\in A\}.
\]
For every \(k\ge2\) there is a saturated quadratic ideal \(J\) in a standard polynomial ring in \(k+m\) variables with this property. For every socle degree \(d\ge2k+2\), among standard graded Artinian Gorenstein quotients whose defining ideal agrees with \(J\) in degrees \(0,\ldots,k\), the entries in degrees \(k+1,\ldots,d-k-1\) are constant, with exact possible common values
\[
                      (2^k-1)m+{\cal R}(A).                         \tag{1}
\]
The remaining entries are fixed. In particular at \(d=2k+2\) or \(2k+3\) this is a spectrum for just the symmetric middle entry or pair. There are examples with arbitrarily long gaps, even for \(d=6,7\) where one fixes only the absence of linears and the exact quadrics. The spectrum can change in characteristic \(p\) versus zero for the same quadratic equations over \(\mathbb Z\), with identical low Hilbert entries.

Conversely, fixing such a low ideal \(J\) which is saturated radical gives a middle interval over an algebraically closed field whenever the fiber is nonempty. The failure is thus not present for a reduced base.

**Prior and scope.** [Zanello, *Interval conjectures for level Hilbert functions*, arXiv:0705.0806, Theorem 2.3](https://arxiv.org/pdf/0705.0806#page=6) already proves middle interpolation when all earlier entries are maximal, both parities, and [Park–Stanley–Zanello](https://arxiv.org/abs/1804.08745) prove the ordinary conjecture in socle degree at most five. The technique of general power addition goes back to [Iarrobino 1984, Theorem 4.8](https://doi.org/10.1090/S0002-9947-1984-0748843-4), and the passage from one power to the next below is its elementary rank-one counterpart. [Migliore–Miró-Roig–Nagel 2005, Example 2.12](https://academicweb.nd.edu/~jmiglior/MMRN1.pdf#page=7) already records characteristic dependence of a relatively compressed maximum for a fixed complete intersection. The new conclusions here are the exact rank-spectrum transfer (1), the arbitrarily long gaps with fixed quadratic-generated low truncation, and the explicit characteristic-dependent second endpoint in that same transfer. Targeted searches did not locate these claims. The prior relative characteristic phenomena and the conjecture of characteristic-independence of numerical level Hilbert vectors in [Migliore–Zanello](https://arxiv.org/abs/1612.05522) are distinct.

## 1. The quadratic base

Write \(A=K1\oplus\mathfrak n\), choose a basis \(e_1,\ldots,e_{m-1}\) of its maximal ideal \(\mathfrak n\), and write \(e_i e_j=\sum_h c_{ijh}e_h\). Take
\[
 S=K[y,t_1,\ldots,t_k,z_1,\ldots,z_{m-1}],\qquad
 J=\big(t_i^2-y t_i,\ z_i z_j-y\sum_h c_{ijh}z_h\big).
\]
Here the first generators run over all \(k\) grid variables and the second over all pairs of local variables. The quotient is free over \(K[y]\), with basis
\[
                         \prod_{i\in E}t_i\cdot (1\ \text{or}\ z_j)
                         \qquad(E\subseteq\{1,\ldots,k\}).
\]
For the local factor this follows directly by defining the free \(K[y]\)-algebra with basis \(1,z_j\) and product \(z_i z_j=y\sum_h c_{ijh}z_h\): the product is associative by the structure constants of \(A\), and the relations reduce all monomials to the indicated basis. Each grid factor is a monic quadratic extension. In particular \(y\) is a nonzerodivisor and \(J\) is saturated: an element killed modulo \(J\) by a power of the irrelevant ideal is killed by that power of \(y\). There is no projective support on \(y=0\), since all the other variables become nilpotent there.

Set \(N=2^k\). Evaluating \(y=1\) and the \(t_i\) at the \(N\) Boolean points identifies the chart with \(A^N\); its degree filtration comes from the displayed basis. Let \(U\subset K^N\) be the evaluations of grid polynomials of degree at most \(k-1\). This is the hyperplane
\[
 U=\{u:\sum_{v\in\{0,1\}^k} \epsilon_v u_v=0\},\qquad
                     \epsilon_v=(-1)^{k-|v|};
\]
the alternating sum picks out the coefficient of \(\prod_i t_i\) in the unique multilinear interpolant. Every \(\epsilon_v\) is nonzero in every characteristic. In particular \(U\) contains no nonzero vector supported at a single site. The degree \(k\) and subsequent pieces in the chart are, respectively,
\[
 W=(K^N\otimes K1)\oplus (U\otimes \mathfrak n),\qquad (S/J)_j=A^N\quad(j\ge k+1). \tag{2}
\]
These are identifications of vector spaces, compatible with multiplication into later pieces.

## 2. Apolarity and the exact fiber

Use a socle functional \(F\in S_d^*\), with \(I(F)_r=\{b\in S_r:F(bc)=0\ \forall c\in S_{d-r}\}\); this is the usual graded inverse system in dual/ divided-power form, so no factorial restriction is needed. A nonzero \(F\) gives a standard graded Artinian Gorenstein quotient of socle degree \(d\), by the defining perfect pairings. Conversely every such quotient comes from its socle functional. Since \(J\) is generated in degree 2, agreement of \(I(F)\) with \(J\) through degree \(k\) implies \(J\subseteq I(F)\). Thus \(F\) is a tuple of functionals \(\lambda_v:A\to K\) via \((S/J)_d=A^N\). Put
\[
 T_v=\{a:\lambda_v(ab)=0\ \forall b\in A\}.
\]
The annihilator condition in degrees \(r\le k\) uses the full partner space \((S/J)_{d-r}=A^N\). Hence it holds precisely when \(W\cap\prod_v T_v=0\): the lower chart pieces are included in \(W\) by multiplying with powers of \(y\). In the central plateau, both partner spaces are full, and the Hilbert entry is \(\sum_v\dim(A/T_v)\).

If some \(\lambda_v=0\), then \(T_v=A\), and a constant vector at that site belongs to the forbidden intersection in \(W\). Otherwise \(T_v\) is a proper ideal, hence contained in \(\mathfrak n\). By (2), a tuple \((a_v)_v\) from \(\prod T_v\) belongs to \(W\) exactly when \(\sum_v \epsilon_v a_v=0\). Thus the condition is the injectivity of this sum map, or equivalently that the \(T_v\) form a direct sum of subspaces of \(\mathfrak n\).

Every nonzero ideal in the local Gorenstein algebra \(A\) contains its one-dimensional socle. Indeed any nonzero ideal has nonzero intersection with the socle by multiplying it by the last nonzero power of the nilpotent maximal ideal. Hence at most one \(T_v\) can be nonzero, and at most one is also sufficient. Fix a Frobenius functional \(\lambda_*\) nonzero on the socle, so its multiplication pairing is nondegenerate. Every \(\lambda_v\) is uniquely \(b\mapsto\lambda_*(a_v b)\); its \(T_v\) is the kernel of multiplication by \(a_v\). All sites but possibly one then contribute \(m\), and the remaining site can contribute any element of \({\cal R}(A)\). This proves (1).

## 3. Long gaps and exact characteristic dependence

For an integer \(n\ge2\), take the local algebra \(A\) with basis \(1,x_1,\ldots,x_n,z\), products \(x_i x_j=\delta_{ij}z\) and \(x_i z=z^2=0\). It is local Gorenstein with socle \(Kz\). Multiplication by a unit has rank \(n+2\). Multiplication by a nonzero element in the span of the \(x_i,z\) has rank 2 if some \(x_i\) coefficient is nonzero (independent image vectors are that element and \(z\)), and rank 1 otherwise. Thus the exact central ranks are
\[
                       R-n-1,\quad R-n,\quad R,\qquad R=2^k(n+2).
\]
The \(n-1\) skipped integers grow without bound at any fixed socle degree \(d\ge6\), by taking \(k=\lfloor d/2\rfloor-1\).

The same *numerical* low Hilbert entries in this example do not have these gaps when the truncation can change. Replace the local algebra by functions on \(m\) affine independent points in \(K^{m-1}\) (the origin and standard coordinate vectors). It has a degree-one chart basis \(1,z_1,\ldots,z_{m-1}\) and equations \(z_i^2=yz_i,z_i z_j=0\) for distinct indices. The entire degree filtration has the same dimensions, with (2) holding for the corresponding complement of the constants. Take a functional supported on all points at all grid sites except one, where it is supported on any nonempty subset. A vector in the kernel of the pairing and in \(W\) would have to be supported at that one site; its nonconstant coefficient functions are in \(U\), so they vanish, and its remaining constant vanishes on the retained point. Thus every rank from \(R-(m-1)\) to \(R\) is realized with the same low entries. In particular the preceding gaps do not refute numerical interpolation.

For the characteristic comparison, take
\[
 A=K[x_1,\ldots,x_n]/(x_1^p,\ldots,x_n^p)\quad(n\ge3,\ p\text{ prime}),\qquad m=p^n,
\]
with its monomial basis. This produces the same integral equations for \(J\) in all characteristics. In characteristic \(p\) every nonunit \(a\) has \(a^p=0\); a nilpotent operator of index at most \(p\) on \(m\) dimensions has rank at most \(m-m/p\). Multiplication by \(x_1\) attains it. Thus the largest non-full central rank is \(R-m/p\).

In characteristic zero put \(s=[t^{\lfloor n(p-1)/2\rfloor}] (1+t+\cdots+t^{p-1})^n\). Multiplication by any nonunit raises the ordinary degree filtration by at least one, so its kernel has dimension at least the largest graded dimension \(s\). The rank \(m-s\) is attained by \(x_1+\cdots+x_n\), by [Stanley's monomial complete-intersection Lefschetz theorem](https://doi.org/10.1137/0601021): the raising map has maximal rank in each pair of adjacent degrees and the dimensions are symmetric and unimodal, so its total rank telescopes to \(m-s\). Thus the largest non-full central rank is \(R-s\). For \(n\ge3\), \(s<m/p\): after fixing the sum of the first \(n-1\) independent uniforms on \(\{0,\ldots,p-1\}\), the probability to get the required sum is \(1/p\) on an interval of \(p\) possible partial sums and zero off it. The partial sum has full support of more than \(p\) values. This proves strict characteristic dependence with the same low Hilbert data.

## 4. Reduced bases do have intervals

Let \(f=\lfloor d/2\rfloor\) and suppose a nonempty family of \(F\in S_d^*\) has \(I(F)_r=J_r\) for \(r<f\), where \(J\) is saturated radical and generated in degrees \(<f\), over algebraically closed \(K\). For any such \(F\) with \(h_f(F)<\dim(S/J)_f\), choose \(g\in I(F)_f\setminus J_f\). There is a projective point \(P\) of the reduced base of \(J\) with \(g(P)\ne0\). The evaluation functionals at \(P\) are consequently outside the appropriate row and column spaces of the middle pairing: one of the corresponding annihilators contains \(g\), and the other contains \(gL^{d-2f}\) for a linear \(L\) not vanishing at \(P\). Adding a nonzero scalar multiple of degree-\(d\) evaluation at \(P\) is then a rank-one update increasing the middle rank exactly by one (choose bases of the source and target separating the two extra directions). The addition vanishes on \(J\), so no lower rank can surpass \(\dim(S/J)_r\) there, and all lower ranks retain that value for a generic scalar, since they have it at scalar zero and there are finitely many of them. Thus the low annihilator remains the specified truncation. Iterate to \(\dim(S/J)_f\), obtaining an interval from any starting value, including the minimum. The proof only requires that \(J_f\) cut out the full degree-\(f\) vanishing space of the projective base; saturation and radicality are a convenient sufficient condition.
