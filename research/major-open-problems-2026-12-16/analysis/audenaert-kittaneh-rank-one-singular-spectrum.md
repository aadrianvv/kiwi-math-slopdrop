# The mixed singular-spectrum problem with a scalar-plus-rank-one Hermitian part

17 December 2026. Research draft, independently proof-checked. This solves one arbitrary-dimensional case of [Audenaert–Kittaneh, §10 Problem 7 (2017)](https://www.impan.pl/shop/publication/transaction/download/product/111309#page=15): both Hermitian spectra are prescribed, as are the singular values of their combination \(A+iB\), and the prescribed spectrum of \(B\) is \(b+t,b,\ldots,b\) for real \(b,t\). The \(A\)-spectrum is arbitrary in sign and multiplicity. The test is a finite univariate factor search, with no continuous matrix or weight variables. It also describes every simultaneous unitary orbit: uniqueness in the positive semidefinite case contrasts with exponentially many orbits for some indefinite spectra. No claim is made for higher rank perturbations.

## 1. Exact finite test and real reconstruction

Fix \(a_1,\ldots,a_n\in\mathbb R\), proposed singular values \(s_1,\ldots,s_n\ge0\), and \(b,t\in\mathbb R\). For \(t=0\) the condition is just that the singular multiset is \(\{\sqrt{a_i^2+b^2}\}\). Assume \(t\ne0\). Set
\[
 P(x)=\prod_{i=1}^n(x-a_i),\qquad
 E(x)=(x^2+b^2)P(x)P(-x)
       -(-1)^n x^2\prod_{i=1}^n(x^2+b^2-s_i^2).
\tag{1}
\]
The real polynomial \(E\) is even, of degree at most \(2n\) by cancellation of the top term. Then the prescribed triple is feasible if and only if there is a real polynomial \(R\) satisfying
\[
 R(x)R(-x)=E(x),\qquad Q(x)=\frac{R(x)-bP(x)}{tx}
             \ \text{is a polynomial},                         \tag{2}
\]
and the rational function \(Q/P\) is proper with no higher-order poles, every pole among the distinct \(a_i\), and nonnegative residues summing to one. Missing residues are zero. Equivalently \(Q/P=\sum_a w_a/(x-a)\) with \(a\) ranging over the distinct \(a_i\) and residues \(w_a\ge0\), \(\sum_a w_a=1\). These are tests on a candidate \(R\) already determined by factorization, not further optimization variables.

The enumeration in (2) is finite. If \(E=0\), only \(R=0\) is possible, giving \(Q/P=-b/(t x)\); the residue test then requires \(b+t=0\) and a zero eigenvalue of \(A\), and specifies all the weight at zero. If \(E\) is a nonzero constant, the only candidates are \(R=\pm\sqrt E\) when \(E>0\), still subject to the residue test. Otherwise \(R\) is a polynomial divisor of \(E\), with degree exactly half that of \(E\); the choice of a monic divisor has only finitely many possibilities, and leading magnitude is determined by the leading coefficient of \(E\), up to a sign for \(R\). Nonreal roots must be chosen in conjugate pairs, but testing real factors already enforces this. Negative leading-square requirements discard a candidate. Coefficient identities or partial fractions give the remaining exact checks, including repeated or zero \(a_i\).

For a successful candidate, take \(A=\operatorname{diag}(a_i)\) and a real vector \(v\) having squared norm \(w_a\) in the \(A=a\) eigenspace, put \(B=bI+t vv^\mathsf T\). This is a real symmetric realization. Furthermore it describes all orbits up to simultaneous unitary conjugation. In fact one may diagonalize \(A\), and \(B=bI+t vv^*\) for a unit vector \(v\), whose squared norms in the eigenspaces of \(A\) are complete invariants under the unitaries commuting with \(A\). Equality of these squared norms allows a unitary within each eigenspace sending one such vector to the other. Thus distinct acceptable \(Q/P\) give distinct simultaneous unitary orbits; there is exactly one orbit per acceptable factor \(R\).

## 2. Rank-two determinant calculation

Let \(A,B\) have this form and \(w_i=|v_i|^2\) in a diagonal coordinate basis (combine them at repeated \(a_i\)). Let \(F(x)=\sum_i w_i/(x-a_i)\), \(Q=PF\). For \(C=A+iB\),
\[
 C^*C=D+(2bt+t^2)vv^*+it(Avv^*-vv^*A),\qquad D=A^2+b^2I.
\]
Use a two-column matrix \(U=[v,Av]\) and the coefficient matrix
\(\left[\begin{smallmatrix}2bt+t^2&-it\\it&0\end{smallmatrix}\right]\).
For a spectral parameter \(z\), set \(f_j=\sum_i w_i a_i^j/(z-b^2-a_i^2)\), \(j=0,1,2\). The two-by-two determinant lemma gives
\[
 \frac{\det(zI-C^*C)}{\det(zI-D)}
   =1-(2bt+t^2)f_0-t^2(f_0f_2-f_1^2).
\]
Here the trace cross-terms cancel, the coefficient matrix has determinant \(-t^2\), and \(f_2=(z-b^2)f_0-1\). At \(z=x^2+b^2\), \(F(x)=xf_0+f_1\), \(F(-x)=-xf_0+f_1\), and thus the same ratio is
\[
 1-\frac{bt}{x}(F(x)-F(-x))+t^2F(x)F(-x).
\]
Multiplying by \(x^2\) rewrites this as
\[
 x^2+b^2-(b+txF(x))(b-txF(-x)).
\]
Since \(\det((x^2+b^2)I-D)=\prod_i(x^2-a_i^2)=(-1)^nP(x)P(-x)\), clearing denominators gives exactly (1)–(2). The rational derivation is made away from poles and zero and gives a polynomial identity everywhere, so it includes collisions and zero or repeated singular values. Conversely constructing \(A,B\) with the tested residues and reversing the identity gives the prescribed characteristic polynomial of \(C^*C\). This proves both directions.


### The small sizes explicitly

At \(n=1\) the condition is \(s_1^2=a_1^2+(b+t)^2\). At \(n=2\) the multiplicity restriction on \(B\) is automatic. In terms of the two \(B\)-eigenvalues \(b_1,b_2\), one can equivalently use
\[
 s_1^2+s_2^2=a_1^2+a_2^2+b_1^2+b_2^2,\qquad
 s_1^2s_2^2=(a_1a_2-b_1b_2)^2+y^2,
\]
where \(y\) can be any point of the closed interval with endpoints
\(b_1a_1+b_2a_2\) and \(b_2a_1+b_1a_2\). Indeed the first equation is the trace of \(C^*C\); in the second, expanding the \(2\times2\) determinant of \(A+iB\) shows fixed real part \(a_1a_2-b_1b_2\) and imaginary part affine in \(|v_1|^2\in[0,1]\) with just these endpoints. The trace and determinant determine the squared singular multiset. This includes vanishing \(t\) and collapsed intervals.

## 3. Positive semidefinite uniqueness and indefinite ambiguity

Suppose \(A,B\succeq0\), so every \(a_i\ge0\), \(b\ge0\), \(b+t\ge0\). For any feasible \(R\) (unless \(R=0\)),
\[
 R(x)/P(x)=(b+t)+t\sum_a \frac{a w_a}{x-a}.
\tag{3}
\]
If some \(a w_a>0\), the residues in the rightmost sum share one strict sign after multiplication by \(t\), so its imaginary part is nonzero off the real line. If all \(a w_a=0\), the whole right side is constant instead. Consequently all zeros of \(R\) are real. For \(x<0\), \(xF(x)=\sum_a w_a x/(x-a)\) lies in \((0,1]\), with strict upper inequality if some \(a w_a>0\). Then \(b+txF(x)\) is positive when \(t\ge0\) or \(b+t>0\); in the remaining case \(b+t=0\) it is strictly positive unless all mass is at \(a=0\), when \(R=0\). Therefore a nonzero feasible \(R\) has only nonnegative real roots. Its multiset of roots is uniquely recovered from \(E\): take every positive root with its multiplicity in \(E\), and half the multiplicity at zero. The leading coefficient sign is positive if \(b+t>0\), since then that is the leading coefficient; if \(b+t=0\) and \(R\ne0\) it is negative, being \(t\sum_a a w_a\). The magnitude is fixed by \(E\). Thus at most one acceptable factor and one simultaneous unitary orbit exist. By replacing a semidefinite part with its negative and taking an adjoint or an overall sign, the same statement holds when each part is semidefinite, irrespective of the two signs.

In general there can instead be \(2^{\lfloor n/2\rfloor}\) inequivalent orbits at the same spectral triple. Take a simple \(A\)-spectrum symmetric about zero, with zero included precisely when \(n\) is odd, and take \(b=0,t=1\). The open consecutive intervals of the \(A\)-spectrum occur in opposite pairs, with one extra self-opposite central interval when \(n\) is even. In each positive interval of a pair, choose two distinct positive interior points \(u,v\); put either \(u,-v\) or \(v,-u\) as the roots of \(Q\) in these two intervals. For the extra central interval choose a fixed nonzero magnitude strictly inside and either sign. Each \(Q\) is monic of degree \(n-1\), strictly interlacing \(P\). The residue \(Q(a_i)/P'(a_i)\) is positive by alternating signs, and their sum is one by the leading asymptote at infinity. All these choices have the same \(Q(x)Q(-x)\). Since \(R=xQ\) in this subcase, the resulting matrices \(A+i vv^*\) all have the same singular spectrum by §2. Their different polynomials \(Q\) give different residues and hence inequivalent orbits by §1. This is an exact common spectral triple, not a generic nonuniqueness assertion.

## 4. Prior and scope

The primary posed target is Audenaert–Kittaneh [2017, Problem 7, p. 29](https://www.impan.pl/shop/publication/transaction/download/product/111309#page=15), also numbered Problem 5 in [their 2012 preprint](https://arxiv.org/abs/1201.5232). Classical rank-one inverse eigenvalue/arrowhead theory gives the nonnegative-residue interlacing test for the Hermitian rational weight, but does not by itself determine the mixed singular-spectrum identity. As a close differently specified prior, [Arlinskii–Tsekanovskii, *Non-self-adjoint Jacobi matrices with a rank-one imaginary part* (2006)](https://doi.org/10.1016/j.jfa.2006.05.002) and follow-ups reconstruct rank-one dissipative Jacobi matrices from their complex eigenvalues, not from the pair of Hermitian marginal spectra and the singular values. No matching scalar-plus-rank-one mixed spectral test or PSD uniqueness statement was found in the targeted searches. This is not a solution for both Hermitian parts of unrestricted eigenvalue multiplicities, nor a polynomial-time complexity claim.
