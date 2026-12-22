# An irreducible counterexample to the Mallows–Sloane degree conjecture

Let \(W=W(E_6)\) act in its six-dimensional reflection representation over \(\mathbb C\), and let \(G=\langle W,-I\rangle\). This is a finite, complex-irreducible group. For \(R=\mathbb C[V]^G\) and
\[
(d_1,\ldots,d_6)=(2,6,10,18,24,26),
\]
the polynomial \(\prod_j(1-t^{d_j})H_R(t)\) has nonnegative integer coefficients and constant coefficient \(1\), but \(R\) has no homogeneous system of parameters of these degrees.

**Original and scope.** [Mallows–Sloane, “On the invariants of a linear group of order 336,” Proc. Camb. Philos. Soc. 74 (1973), 435–440, §2, printed p.436](https://doi.org/10.1017/S0305004100077161) ([full author-paper mirror](https://www.academia.edu/51797183/On_the_invariants_of_a_linear_group_of_order_336)) ask whether every expression of the ordinary Poincaré series as \((1+\sum_i t^{b_i})/\prod_j(1-t^{d_j})\) comes from primary invariants of degrees \(d_j\) and a free basis of homogeneous secondary invariants of degrees \(0,b_i\). The original unrestricted assertion was already refuted by Stanley’s reducible three-dimensional abelian example, as recorded in [Sloane 1977, p.101](https://www.researchgate.net/profile/N-Sloane/publication/239972969_Error-Correcting_Codes_and_Invariant_Theory_New_Applications_of_a_Nineteenth-Century_Technique/links/55b2412308aec0e5f43167b0/Error-Correcting-Codes-and-Invariant-Theory-New-Applications-of-a-Nineteenth-Century-Technique.pdf#page=20) and [Stanley 1979, §3, printed p.481](https://math.mit.edu/~rstan/pubs/pubfiles/38.pdf#page=7). [Thiéry’s 1999 thesis, §11.3.2, p. 171](https://nicolas.thiery.name/Preprints/Thiery.IAGR/Thiery.IAGR.pdf#page=172) explicitly reports the irreducible version as open; his [2000 article, §4](https://arxiv.org/pdf/0812.3082#page=6) likewise singles it out, citing Dixmier (1991), p. 5. An earlier counterexample to this restriction already follows from [Galetto–Geramita–Wehlau, Remark 7, p. 5 (2016 preprint; 2019 publication)](https://arxiv.org/pdf/1610.06610#page=5): rescaling their weights \((1,2,3,4)\) and proposed degrees \((2,2,5,12)\) by two gives exactly a positive-numerator counterexample for the polynomial invariant ring of the irreducible reflection group \(B_4\). Their numerator has coefficients 2 as well as 0 and 1. The construction below instead uses \(\langle W(E_6),-I\rangle\) and a binary numerator; it is not a new closure of the general irreducible question. The example is not a claim about only irreducible representations of symmetric groups, nor about the separate exact-universal-denominator version studied by [Zhang–Nan–Ma (2024)](https://doi.org/10.1515/math-2024-0001); e.g. their Example 2.8(b) uses a reducible cyclic representation, and tests a different denominator condition. No earlier copy of this specific \(E_6\) construction was located.

## 1. The invariant ring

The group \(W(E_6)\) is complex-irreducible: if a nonzero invariant subspace contains \(v\ne0\), then \(v\) pairs nontrivially with some simple root, and subtracting its reflection puts that simple root in the subspace. Reflecting it in neighboring simple roots and propagating along the connected Dynkin diagram puts all simple roots in the subspace. Adding the commuting scalar \(-I\) preserves irreducibility and finiteness.

By Chevalley’s theorem and the \(E_6\) degrees ([Springer’s Weyl-group invariant table, Theorem 24(c)](https://sites.math.washington.edu/~billey/classes/Hopf.algebra/bulletins/SpringerYaleNotes.pdf#page=137)), choose homogeneous algebraically independent \(W\)-invariants \(f_2,f_5,f_6,f_8,f_9,f_{12}\) freely generating \(\mathbb C[V]^W\). The scalar \(-I\) changes the signs of exactly \(f_5,f_9\). Set \(X=f_5^2\), \(Y=f_9^2\), \(Z=f_5f_9\), of degrees \(10,18,14\). Thus
\[
R=\mathbb C[f_2,f_6,f_8,f_{12},X,Y,Z]/(Z^2-XY)
=\mathbb C[f_2,f_6,f_8,f_{12},X,Y]\,(1\oplus Z).
\]
Indeed, in any invariant monomial the two odd generators have exponents of the same parity, so the two indicated module summands are direct and exhaustive. In particular
\[
H_R(t)=\frac{1+t^{14}}
 {(1-t^2)(1-t^6)(1-t^8)(1-t^{10})(1-t^{12})(1-t^{18})}.
\]

## 2. The spurious positive denominator

Replace degrees \(8,12\) by \(24,26\). With \(z=t^2\), the resulting numerator is
\[
\frac{(1+z^7)(1-z^{12})(1-z^{13})}{(1-z^4)(1-z^6)}
 = \frac{(1+z^7)(1+z^6)(1-z^{13})}{1-z^4}
 = \sum_{a\in\{0,4,6,7,8,10,11,12,14,15,16,18,22\}} z^a .
\]
For a direct check, before multiplication by \(1-z^{13}\), there is one progression of powers with step four from each of the starts \(0,13,6,7\) in residues \(0,1,2,3\), respectively. After translation by \(13\), the first powers in those residues are \(20,13,26,19\); subtracting truncates the progressions without negative coefficients. The numerator has thirteen monomials, one of degree zero, exactly the required formal shape.

## 3. Why no parameter system exists

Take the graded quotient \(R\twoheadrightarrow \mathbb C[f_8,f_{12}]\) setting \(f_2,f_6,X,Y,Z\) to zero; the relation descends to zero and this quotient is a polynomial ring in two indeterminates. All its nonzero homogeneous degrees are multiples of \(4\). Of the proposed degrees \(2,6,10,18,24,26\), only \(24\) is divisible by \(4\), so at most one proposed parameter can have nonzero image in the quotient.

If a homogeneous system of parameters existed, \(R\) would be finite over the subalgebra generated by them. Passing to the quotient would make the two-dimensional polynomial ring finite over the subalgebra generated by their images. The latter is generated by at most one element and has dimension at most one, contradicting dimension preservation for an integral extension. This rules out the asserted primary invariants and hence the full matched decomposition.
