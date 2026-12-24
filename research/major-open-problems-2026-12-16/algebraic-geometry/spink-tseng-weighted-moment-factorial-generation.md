# A factorial generation bound for weighted moments, and the exact first-\(k\) denominator degree

Let \(R\) be a commutative ring and \(m_1,\dots,m_k\in R\) such that every nonempty partial sum \(m_J=\sum_{i\in J}m_i\) is a unit. Put \(p_n=\sum_i m_i x_i^n\) in \(S=R[x_1,\dots,x_k]\), with \(p_0=\sum_i m_i\). Write \(B=R[p_1,\dots,p_k]\).

**Theorem.** The \(p_1,\dots,p_k\) are algebraically independent over \(R\) in the sense that \(R[t_1,\dots,t_k]\to B\) is an isomorphism. The \(B\)-algebra \(S\) is finite locally free of rank \(k!\). Consequently, with \(D=k\,k!\), there is a monic polynomial \(H(z)\in B[z]\) of degree \(D\) annihilating every \(x_i\), and
\[
 R[p_1,p_2,\dots]=R[p_1,\dots,p_{\max\{k,D-1\}}].
\]
These assertions specialize from the universal ring of integral weights with all nonempty partial sums inverted, even to nonreduced rings or positive characteristic.

If \(R=\mathbb C\) and the distinct weight values have multiplicities \(r_1,\dots,r_s\), the minimum degree of a nonzero common annihilating polynomial in \(\operatorname{Frac}(B)[z]\) is **exactly**
\[
 D_{\boldsymbol r}= \frac{k\,k!}{r_1!\cdots r_s!}.
\]
A monic minimizer already has coefficients in \(B\). In particular the degree \(D\) is optimal for distinct weights if all denominator coefficients are required to use only the first \(k\) moments. The minimum here is **not** the minimum number of moments generating the algebra.

In [Spink–Tseng, *Incidence strata of affine varieties with complex multiplicities*, Conjecture 1.11, printed p. 6](https://arxiv.org/pdf/1903.05011#page=6), the proposed sharp bounds for the two pointwise maxima and the uniform family are \(2^k-1\). We prove the uniform upper bound \(N_k\le\max\{k,k\,k!-1\}\), and the same bound pointwise (with the sharper \(D_{\boldsymbol r}\) in place of \(D\) for fixed repeated weights). Their printed comparison on p. 6 is approximately \((k!)^k\) pointwise and \(2^{k^2}(k!)^k\) uniformly via effective Nullstellensatz, and roughly \((k!)^{2k}\) through their explicit construction. Thus this is a different growth order, not the claimed sharp exponential. The cases already established in their Theorem 1.12 remain credited. [Brookner–Corwin–Etingof–Sam, Prop. 2.6 and Rem. 2.7, printed p. 4](https://arxiv.org/pdf/1410.5096#page=4) contain the fiberwise Vandermonde argument and qualitative finite generation. [Spink–Tseng §6, printed pp. 18–19](https://arxiv.org/pdf/1903.05011#page=18) already use Cayley–Hamilton and the product of individual polynomials, but on a much larger bounded monomial spanning list. The improvement here is the exact relative module rank via the regular sequence and its use in that argument, plus optimality of the first-\(k\) denominator mechanism. [Etingof–Rains](https://arxiv.org/abs/1507.07485) study special symmetry and Cohen–Macaulayness, not this general bound. Focused searches found no later bound of this exact form; no priority certification is asserted.

## 1. Relative rank \(k!\) and generation

Work first over the domain \(U=\mathbb Z[m_1,\dots,m_k,\{m_J^{-1}\}_{J\ne\varnothing}]\), with \(m_i\) indeterminates. In every geometric residue fiber, the equations \(p_1=\cdots=p_k=0\) have just the origin as a set. Indeed, group nonzero coordinate values as distinct \(z_1,\dots,z_t\), with corresponding block weight sums \(w_\ell\ne0\). The first \(t\) moment equations say \(\sum_\ell w_\ell z_\ell^j=0\) for \(1\le j\le t\). The matrix is Vandermonde times the diagonal of the \(z_\ell\), so is invertible in every characteristic, a contradiction unless \(t=0\).

In each fiber polynomial ring the \(k\) homogeneous polynomials are thus a system of parameters; they are a regular sequence by Cohen–Macaulayness of the polynomial ring. The quotient has Hilbert polynomial as a graded finite vector space
\[
 \sum_d b_d q^d=\frac{\prod_{j=1}^k(1-q^j)}{(1-q)^k}
   =\prod_{j=1}^k(1+\cdots+q^{j-1}).
\]
In particular \(b_d=0\) for \(d>k(k-1)/2\) and \(\sum b_d=k!\).

This gives the relative statement without any assumed flatness of an incidence stratum. For each \(d\), the degree-\(d\) quotient \(M_d=(S/(p_1,\dots,p_k))_d\) is the cokernel of the finite free \(U\)-matrix \((f_j)\mapsto\sum_j p_j f_j\) on \(\bigoplus_{j=1}^k S_{d-j}\to S_d\) (negative degrees zero). This matrix has the same rank \(h=\dim S_d-b_d\) in every residue field. All \((h+1)\)-minors vanish in \(U\) since it is reduced; a rank-\(h\) minor is a unit locally at each prime. Local row/column elimination by the unit block reduces the remaining block to zero, so \(M_d\) is locally free of rank \(b_d\), including \(M_d=0\) beyond the stated top degree.

On an open neighborhood of each base prime, choose homogeneous lifts \(v_{d,\ell}\) of bases of the finitely many nonzero \(M_d\). Over \(U[t_1,\dots,t_k]\), \(\deg t_j=j\) and \(t_j\) acts as \(p_j\). The graded homomorphism
\[
 \bigoplus_{d,\ell} U[t_1,\dots,t_k] (-d)\longrightarrow S,\qquad 1_{d,\ell}\longmapsto v_{d,\ell}
\]
on that neighborhood is surjective degree by degree: take the class modulo \((p_1,\dots,p_k)\), then use induction on the degree of each remainder coefficient. Both sides have the same rank in each degree, by the displayed Hilbert series times \(\prod_j(1-q^j)^{-1}\). Each graded map is therefore an isomorphism between finite free modules of equal rank. Since the module rank \(k!\) is positive, the polynomial-ring action is faithful. This proves precisely the finite locally free algebra and base injection claimed. Base-changing \(U\to R\) retains the finite locally free module of positive rank and the polynomial ring, hence the faithful action and the result for arbitrary \(R\).

Multiplication by \(x_i\) on this rank-\(k!\) module has a monic characteristic polynomial \(H_i(z)\in B[z]\) of degree \(k!\), defined on trivializations and independent of choice, hence global. Cayley–Hamilton implies \(H_i(x_i)=0\) in \(S\). Take \(H=\prod_i H_i=z^D+\sum_{\ell=1}^D h_\ell z^{D-\ell}\), \(h_\ell\in B\). For every \(n\ge D\), multiply \(H(x_i)=0\) by \(m_i x_i^{n-D}\) and sum:
\[
 p_n=-\sum_{\ell=1}^D h_\ell p_{n-\ell}.
\]
All the coefficients use only \(p_1,\ldots,p_k\); \(p_0\) is a scalar. This gives generation by the stated cutoff (for \(k=1\), keep \(p_1\)). Over \(\mathbb C\), Newton identities equate the first \(N\) moment generators with the first \(N\) generalized Chow coefficients used in the source. Uniform formulas in \(U\) give the family bound after tensoring with \(\mathbb C\); the direct formulas for each specialization give the pointwise upper bound without any reducedness claim for the scheme-theoretic family fiber.

## 2. Sharp denominator degree over the field of the first \(k\) moments

Here the weights are fixed admissible complex numbers, \(L=\mathbb C(x_1,\dots,x_k)\), \(K=\mathbb C(p_1,\dots,p_k)\). By §1 \([L:K]=k!\). Let \(G\) be the group permuting equal weights, \(G_i\) its stabilizer of the mark \(i\); if \(m_i\) has multiplicity \(r\), then \(|G_i|=|G|/r\). Consider the finite map
\[
 F_i(x)=(p_1(x),\dots,p_k(x),x_i)
\]
onto the irreducible hypersurface \(Y_i\subset\mathbb A^{k+1}\); it is finite since the polynomial ring in all \(x_i\) is already finite over \(B\). At a generic image point, the hypersurface is smooth, and all preimages have distinct coordinates: the finite image of the locus \(x_a=x_b\) has dimension at most \(k-1\). In coordinates \((y_1,\dots,y_k,z)\), write a nonzero normal covector as \((c_1,\dots,c_k,c_z)\), and let \(Q(T)=\sum_{j=1}^k j c_j T^{j-1}\). The chain rule at any such preimage gives
\[
 m_\nu Q(x_\nu)=0\quad(\nu\ne i),\qquad m_i Q(z)+c_z=0.
\]
The polynomial \(Q\) is not zero, since characteristic zero would then imply all \(c_j=0\) and the last equation would give \(c_z=0\). Its degree is at most \(k-1\), so the \(k-1\) other coordinates are exactly its roots and \(Q(z)\ne0\). This includes \(k=1\), where \(Q\) is a nonzero constant. Thus a generic marked image determines the unordered set of all coordinates. If two preimages have those same coordinates, the weights at each of them are determined by the moment equations from \(p_0,\dots,p_{k-1}\) using the ordinary Vandermonde on those \(k\) coordinates. The marked point's label \(i\) is fixed; the remaining ambiguity is exactly \(G_i\). Hence \([L:K(x_i)]=|G_i|\) by generic degree in characteristic zero, and the minimal polynomial of \(x_i\) over \(K\) has degree \(k!r/|G|\).

If \(Y_i=Y_j\), apply the same normal covector at a common generic point. Since \(Q(z)\ne0\), the marked weight \(-c_z/Q(z)\) is determined, so \(m_i=m_j\). Conversely equal weights give the same hypersurface by relabeling. The minimal polynomials over \(K\) are therefore identical within a weight class and pairwise distinct across classes: a hypersurface extending the minimal polynomial is recovered as the closure of that horizontal generic locus. Any common annihilator over \(K\) is divisible by their product. Each minimal polynomial is monic with coefficients integral over \(B\) since \(x_i\) is integral over \(B\) (its field conjugates are also integral); \(B\) is a polynomial ring, hence integrally closed, so the coefficients lie in \(B\). Their product attains \(\sum_{\text{classes}}k!r/|G|=k\,k!/|G|\). Using it in the recurrence gives the stronger repeated-weight bound \(\max\{k,D_{\boldsymbol r}-1\}\).

Equivalently these are the exact minimum degrees of a denominator over \(K\) in a rational representation of \(\sum_i m_i/(z-x_i)\): its reduced denominator over \(L\) has exactly the distinct roots \(x_i\), with no cancellation because \(m_i\ne0\). This also supplies a bounded rational representation over the moment algebra in the sense of [Gómez-Gonzáles and Wolfson, Problem 35, printed p. 12](https://www.pims.math.ca/files/problems.pdf#page=12), with numerator leading coefficient \(p_0\) (normalized to monic by first dividing the rational function by \(p_0\); the literal both-monic formulation presupposes that normalization). If one requires only an upper bound there, multiplying the moment expansion at infinity by \(H(z)\) shows numerator coefficients use \(p_0,\dots,p_{D-1}\). There is no implication that an optimal denominator over a larger moment algebra must have this degree.

## 3. Related reconstruction distinction

The same normal calculation for the unmarked hypersurface parametrized by \((p_1,\dots,p_{k+1})\) recovers the polynomial with all \(k\) nodes as its roots, rather than all but a marked one: the normal gives \(Q\) of degree at most \(k\) vanishing at all nodes, and it is nonzero. Thus the first \(k+1\) moments determine the generic weighted point up to equal-weight permutations for all admissible complex weights. This says only generic identifiability, not generation; e.g. at the total collision one must also control nontrivial scheme structure. The usual Vandermonde comparison of two weighted measures with at most \(2k\) total distinct atoms shows that \(2k-1\) moments plus the common scalar \(p_0\) determine the associated weighted atomic measure, or equivalently the closed point in the full moment image; they need not determine the labeled coordinates when nodes collide. Neither assertion implies the conjectured sharp scheme-theoretic cutoff.
