# Fixed-codimension enumeration of distinct pure O-sequences

For fixed \(r\ge2,\ t\ge1\), let \(N_{r,t}(e)\) be the number of distinct pure \(O\)-sequences of codimension exactly \(r\), type exactly \(t\), and socle degree \(e\). We count Hilbert **vectors**, not monomial ideals or marked exponent sets. Then \(N_{r,t}(e)\) is an effectively computable eventual quasipolynomial of degree exactly \(t(r-1)\) on every residue class of its eventual period. In particular
\[
 N_{r,t}(e)=\Theta_{r,t}(e^{t(r-1)})\qquad (e\to\infty).
\]
In codimension two and \(t\ge2\) it is exactly \(p_{t+1}(e+2)\), where \(p_j(m)\) is the number of partitions of \(m\) into exactly \(j\) positive parts. This addresses [Boij–Migliore–Miró-Roig–Nagel–Zanello, Question 9.6(b),(d)](https://arxiv.org/pdf/1003.3825#page=75) in the fixed-\((r,t)\) direction: a finite algorithm gives the whole sequence and eventual polynomials, with the growth exponent exact. It does not assert an elementary closed formula for the period or the coefficients in general, or the level-Hilbert comparison in Question 9.6(c),(e).

Their prior chapter 5 exact type-one count and their asymptotics in the other parameter directions are distinct. Their Proposition 4.5 already identifies binary pure \(O\)-sequences with the binary level Hilbert functions; the partition formula below is also a direct enumeration from the prior binary Hilbert–Burch characterization. The quasipolynomial mechanism uses [Woods's Presburger counting theorem, Theorem 1.10](https://arxiv.org/pdf/1211.0020#page=3); the degree calculation needs a separate lower bound on the number of distinct Hilbert vectors.

## 1. Counting one representative per Hilbert vector

A type-\(t\) pure order ideal of degree \(e\) is the union of boxes \(\prod_{j=1}^r[0,a_{ij}]\), \(1\le i\le t\), for distinct vectors \(a_i\in\mathbb Z_{\ge0}^r\) with \(\sum_j a_{ij}=e\). Their equal degree ensures that precisely these \(t\) vectors are maximal. The codimension is exactly \(r\) iff for each \(j\) some \(a_{ij}>0\). For any nonempty \(S\subseteq[t]\) put \(w_{S,j}=1+\min_{i\in S}a_{ij}\). If \(H_{\mathbf a}(z)\) is the Hilbert polynomial, inclusion-exclusion gives its sparse numerator
\[
 (1-z)^r H_{\mathbf a}(z)
 =\sum_{\varnothing\ne S\subseteq[t]}(-1)^{|S|+1}
     \prod_{j=1}^r(1-z^{w_{S,j}}). \tag{1}
\]
There are at most \(M=(2^t-1)2^r\) signed terms on the right, with exponents sums of selected \(w_{S,j}\).

For fixed \(r,t\), equality of the Hilbert polynomials for two exponent tuples is a Presburger relation. Introduce the finitely many \(w_{S,j}\) by linear comparisons and finite choices of the minimizing index. Expand the two right sides of (1) formally and subtract. Over the finitely many labeled terms in the difference, take the disjunction of those partitions into blocks whose signs sum to zero in each block. For each such partition require equality of exponents within blocks and inequality for exponents in different blocks. These are linear tests, and say precisely that the polynomial difference vanishes. Multiplication by \((1-z)^r\) is injective, so these are precisely Hilbert-vector coincidences.

In the finite parameter fiber of degree \(e\), require in addition that the tensor of cap exponents \(\mathbf a\) be lexicographically least among all admissible tuples with the same Hilbert polynomial. This is one further Presburger condition, denying existence of a smaller equivalent tuple. Its count is exactly \(N_{r,t}(e)\). Woods's theorem gives a piecewise quasipolynomial, hence an eventual quasipolynomial in this one nonnegative parameter. The procedure is effective: the explicit finite formula can be subjected to Presburger quantifier elimination and the rational-polyhedron lattice-counting construction in that theorem, producing the exact counting function and eventual residue polynomials. No complexity bound in \(r,t\) is intended.

## 2. Exact degree: many generic, distinguishable box unions

The number of labeled cap tensors is at most \(\binom{e+r-1}{r-1}^t=O_{r,t}(e^{t(r-1)})\). Suppose now \(r\ge3\), write \(u_{ij}=a_{ij}+1\), and let \(E=e+r\), so every row sums to \(E\). Consider tensors with every \(u_{ij}>1\) and
\[
 u_{1j}<u_{2j}<\cdots<u_{tj}\quad(j<r),\qquad
 u_{1r}>u_{2r}>\cdots>u_{tr}.
\]
The last inequalities follow from the first and the common sum. This chamber has \(\Omega_{r,t}(E^{t(r-1)})\) integer points: choose the first \(r-1\) entries in each row independently from short intervals of length proportional to \(E\), strictly increasing from row to row, with all upper endpoints bounded away from \(E/(r-1)\), and let the last coordinate absorb the remainder.

Inside this chamber every exponent in (1) is a fixed linear expression in the \(u_{ij}\). For each \(i\) and \(j<r\), the singleton-box term \(S=\{i\}\) containing all variables except \(j\) has exponent \(E-u_{ij}\). The only expressions which can agree identically with this one on the row-sum affine space must contain exactly the same \(r-1\) symbols \(u_{i\ell}\), \(\ell\ne j\). To see this, the difference of the two linear forms would have to be constant in each row of coefficients. In row \(i\) the reference uses both zero and one coefficients, so a nonzero constant difference is impossible with \(0/1\) coefficients. The other rows would then have to add all \(r\) symbols of a row or none; adding all \(r\) would reuse a coordinate already selected. Thus a possible identical exponent uses just those \(r-1\) symbols. In a box intersection realizing those minima, the presence of the \(r\)-th coordinate requires \(i=\max S\), whereas the presence of a retained coordinate below \(r\) requires \(i=\min S\). Hence \(S=\{i\}\) and this occurrence is unique.

Discard the finitely many proper equality hyperplanes on which one of these reference exponents agrees accidentally with a different expression. Each exceptional hyperplane removes at most \(O_{r,t}(E^{t(r-1)-1})\) integer points, since the free coordinates range over \(O(E)\) and one is determined by the others. If a candidate equality becomes a nonzero constant times \(E\) after eliminating the last coordinates, it removes none. Every \(E-u_{ij}\) for \(j<r\) now appears with nonzero coefficient in (1). For a given Hilbert polynomial, each such \(u_{ij}\) can therefore be recovered up to at most \(M\) choices from its numerator support by subtracting an exponent from \(E\). The last coordinates are fixed by their row sums, so any Hilbert polynomial is represented by at most \(M^{t(r-1)}\) tuples in this retained chamber. This gives the matching lower bound for all sufficiently large \(e\). In conjunction with the eventual quasipolynomial, these uniform two-sided bounds force degree \(t(r-1)\) in each of its residue polynomials.

## 3. Binary exact count

With \(r=2,\ t\ge2\), write the maximal monomials as \(x^{a_i}y^{e-a_i}\) with \(0\le a_1<\cdots<a_t\le e\). The consecutive positive gaps
\[
 w_0=a_1+1,\quad w_i=a_{i+1}-a_i\ (1\le i<t),\quad w_t=e-a_t+1
\]
sum to \(e+2\). Adding the rectangles in order shows that the union rank series is the sum of the \(t\) box polynomials minus the \(t-1\) consecutive intersection polynomials: for each new box its overlap with the previous union is just its intersection with the immediately previous box. Multiplying by \((1-z)^2\) and telescoping gives
\[
 (1-z)^2H(z)=1-\sum_{i=0}^t z^{e+2-w_i}+t z^{e+2}.
\]
Thus the multiset of gaps, not their order, is precisely the Hilbert invariant; every partition of \(e+2\) into \(t+1\) positive parts gives such a multiset and hence actual distinct maxima. Both variables occur since \(t\ge2\). The standard fixed-length partition asymptotic or elementary lattice count proves growth degree \(t\). For \(t=1\) the codimension-two count is the prior partition count for \(e\) into two positive caps, of growth degree one. In codimension one there is only one type-one sequence for each positive \(e\), and none at type \(t\ge2\).
