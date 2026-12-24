# Maximal infinite Betti numbers for points on Clements–Lindström schemes

Research draft. The algebraic proof below stands independently of the companion's computations.

**Theorem (Caviglia–Sammartano Conjecture 4.1).** Let \(k\) be any field,
\[
 A=k[x_1,\ldots,x_n]/(x_1^{e_1},\ldots,x_n^{e_n}),
 \qquad R=A[w],\qquad 2\le e_1\le\cdots\le e_n\le\infty,
\]
where infinite powers are omitted. For a finite colength \(d\) attainable in \(A\), let \(C_A(d)\) be the monomial ideal whose \(d\) standard monomials are the first \(d\) admissible monomials, in order of increasing degree and, within each degree, lexicographically **smallest** first (\(x_1>\cdots>x_n\)). Put \(C(d)=C_A(d)R\). For every homogeneous saturated ideal \(I\) of \(R\) with constant Hilbert polynomial \(d\),
\[
                       \beta_i^R(I)\ \le\ \beta_i^R(C(d))
                      \qquad(i\ge0).
\]
Here \(\beta_i^R\) denotes the total number of generators of the \(i\)-th term of the minimal graded free resolution over \(R\) itself, possibly infinite in length. In particular one and the same subscheme attains all bounds.

This is [Caviglia and Sammartano, *Syzygies in Hilbert schemes of complete intersections*, Conjecture 4.1](https://arxiv.org/pdf/1903.08770v3#page=11). Their Theorem 3.7 treats Betti numbers over the polynomial ring, and their Theorem 4.3 treats the displayed question when every finite exponent is two and the characteristic is zero. The [2019 first version, Conjecture 5.1](https://arxiv.org/pdf/1903.08770v1#page=16) proposed a broader problem for arbitrary Hilbert polynomials; the result here is the **points** question in the final version, not that broader statement. We use and explain their slice compression principle (Proposition 3.2). [Murai–Peeva](https://doi.org/10.1112/S0010437X1100741X) compare intrinsic Betti tables at a fixed Hilbert **function** in characteristic zero; this does not compare the different functions at fixed colength, and the proof below uses no restriction on characteristic. Lex-plus-powers comparisons over the ambient polynomial ring at a fixed Hilbert function concern yet another resolution. The [arithmetic companion](caviglia-sammartano-infinite-check.md) tests the statement independently via direct finite-field Tor calculations. The key issue for larger powers is a periodic transition spanning the entire last axis. For the extremal ideals, only pure corners within a block of equal largest powers can cause cancellation there; their exact correction has controlled signs.

## 1. Reduction and characteristic-free pair moves

We prove the stronger artinian-section statement for every homogeneous ideal of colength \(d\) in \(A\). This suffices: after extending the field to its algebraic closure, a general linear form is regular on \(R/I\) for \(d>0\), by saturation and prime avoidance. It may be chosen with nonzero \(w\)-coefficient. Replacing \(w\) by this form is an automorphism, and section by it preserves all Betti numbers: the minimal free resolution remains exact by regularity on the ring and quotient and remains minimal. The section has length \(d\). Extension from \(A\) to \(R\) preserves the Betti numbers of \(C_A(d)\) by flatness. Ideal and quotient Betti numbers agree up to the usual index shift for proper homogeneous ideals. The case \(d=0\) is immediate. Field extension does not alter any Betti numbers.

A monomial ideal is called strongly stable when replacing any one variable by an earlier variable preserves membership whenever the result is admissible. It suffices to prove the section statement for strongly stable monomial ideals. For clarity we give a characteristic-free reduction using the polarization/initial-pair method of [Murai–Peeva, §4.6](https://doi.org/10.1112/S0010437X1100741X), without primitive roots of unity.

Write \(S=k[x_1,\ldots,x_n]\), \(P=(x_i^{e_i})\) and \(L\supseteq P\) for the preimage. Simultaneous initial ideals of a homogeneous pair \(P\subseteq L\) can only increase the graded Betti numbers of \(S/L\) over \(S/P\). Indeed, filter the reduced bar complex computing Tor against \(k\) by total monomial position in each internal degree: use the standard-monomial bases of \(S/L\) and of the positive part of \(S/P\), assigning to a tensor the product of its monomials and filtering by increasing spans. Multiplication has the prescribed leading position or reduces to smaller positions. The associated graded complex is the bar complex for the initial pair. Each differential has rank at least its associated graded rank, and the filtrations in fixed internal degree are finite. We may thus start with monomial \(L\).

If \(L/P\) is not strongly stable, choose a violating pair of variables \(a=x_i,b=x_j\), \(i<j\), with caps \(\alpha=e_i\le\beta=e_j\). Partially polarize both \(P,L\) in \(a,b\), using \(\alpha,\beta\) distinct factors respectively, and for infinite exponents using any sufficiently large finite numbers of factors (larger than the degrees under consideration, as specified below). This preserves the Betti numbers over the corresponding quotient rings: identification of repeated copies with their originals is by a common regular sequence on the polarized ring and its quotient module, so specializes a minimal resolution to a minimal resolution. For the elementary regularity check split only the *highest* occurrence at a time: if the largest exponent is \(D\ge2\), replace \(a^D\) by \(a^{D-1}a'\). For this latter operation \(a-a'\) is regular: on each slice with the other variables fixed, the surviving quotient of \(k[a,a']\) is by \(0\), by a pure power \(a^s\) with \(0\le s<D\), or by \(a^{D-1}a'\). None of the nonunit generators has a common factor with \(a-a'\). Repeat with decreasing \(D\) for both ideals, including unused variables if necessary, proving the assertion.

Choose lists of linear factors \(A_1,A_2,\ldots\) and \(B_1,B_2,\ldots\) in \(a,b\), monic in \(a\), all distinct, of those lengths. Write \(A_{[s]}=\prod_{\ell=1}^s A_\ell\) and likewise \(B_{[s]}\). If \(\beta<\infty\), impose
\[
 B_{[\beta]}= A_{[\alpha]} U + c b^\beta,\qquad c\ne0,
 \tag{1}
\]
with \(U\) monic in \(a\). This is possible in every characteristic. Take \(A_{[\alpha]}U\) a product of \(\beta\) distinct monic factors. Setting \(b=1\) gives a squarefree polynomial with nonzero derivative. A general nonzero constant shift again has distinct roots and avoids every root of the original polynomial. If \(\beta=\infty\) impose no such constraint.

Apply an invertible linear change in the enlarged polynomial ring sending the copies of \(a,b\) to their chosen factors plus an independent dummy variable for each copy except the first of each letter, which go to \(A_1,B_1\) themselves. Invertibility follows from independence of these two forms. Take an initial ideal by a block order comparing the original variables first by graded lex (including \(a>b\)), then dummies. Thus for homogeneous elements a nonzero specialization setting dummies to zero has the same leading monomial as the original element whenever this specialization is nonzero. The new initial of the polarized \(P\) contains \(P\): use \(A_{[\alpha]}\) and, for finite \(\beta\), the difference in (1), lifting both to the enlarged ring. Equality after extending \(P\) by dummy variables follows by Hilbert series.

Fix the powers of all variables other than \(a,b\) in an admissible monomial and its total \(a,b\)-degree \(D\). The admissible indices of \(a^u b^{D-u}\) lie between \(\max(0,D-\beta+1)\) and \(\min(D,\alpha-1)\) (no constraint from infinite bounds). For every occupied index in \(L/P\), the changed polarized ideal specializes, modulo the fixed outside monomial, to a space containing
\[
                       A_{[u]} B_{[D-u]} .
\]
Indeed the polarized product is divisible by a polarized generator. Use lists long enough for every required degree, e.g. through the first total degree in which all admissible monomials belong to the ideal, and all generating degrees.

Reduce these forms first by \(A_{[\alpha]}\) if applicable and then discard terms divisible by \(b^\beta\) if applicable, using (1). For each threshold \(h\) in the admissible index range, the projections of the forms with indices \(u\ge h\) to the coefficients of \(a\)-exponent at least \(h\) are independent. Before discarding the low terms they remain divisible by \(A_{[h]}\) and independent: setting \(b=1\) and evaluating successively at the roots of \(A_{u+1}\) gives triangular independence, since larger indices vanish there and the diagonal values are nonzero. When \(\alpha=\infty\), include a spare \(A\)-factor for the last evaluation. A nonzero combination divisible by the monic \(A_{[h]}\) cannot have \(a\)-degree less than \(h\). Discarding \(b^\beta\)-terms affects only exponents below the admissible lower bound. This proves the projection assertion.

Consequently row reduction yields at least as many occupied indices at or above every threshold as before, and as many occupied indices in total. The reductions use multiples of the transformed polarized \(P\), so the pivots are actual initial monomials in the original variables. Summing over slices gives all required dimensions through the full-degree cutoff; in that degree the ideal contains all monomials in the original variables and hence also in all larger original degrees. The extended monomial ideal of such pivots must equal the whole new initial by equality of Hilbert series from polarization. In particular no generator involving dummies is needed. Passing to this initial pair and removing the polynomial dummy extension therefore does not decrease Betti numbers.

Some choice gives strict improvement. In a violating slice there is an occupied \(u\) with a gap at \(u+1\), where \(D-u=j\ge1\). Compare two orders of the \(B\)'s interchanging \(B_j,B_{j+1}\) (the spare factor exists since \(j<\beta\) or by choice). All occupied indices above \(u+1\) are unchanged; the two versions of the \(u\)-form span a space containing \(A_{[u+1]}B_{[j-1]}\), since the interchanged factors span both letters. Together with the higher forms it is independent after projection to exponents at least \(u+1\), by the preceding argument. Thus at least one ordering strictly increases this threshold count, with no count decreasing in any slice. Repetition terminates, since the finite sum of lexicographic ranks of occupied monomials up to the full-degree cutoff strictly increases. This proves the desired reduction.


## 2. Slice lengths

We write \(A=B[x]/(x^e)\) with \(x=x_n,\ e=e_n\), omitting the relation if \(e=\infty\). For a strongly stable monomial ideal \(J\), write \(J=\bigoplus_{a=0}^{e-1}J_ax^a\). Then \(J_a\subseteq J_{a+1}\) and \(\mathfrak m_B J_{a+1}\subseteq J_a\), where \(\mathfrak m_B\) is the homogeneous maximal ideal. The colengths \(d_a=\dim_k B/J_a\) sum to \(d\), and each \(J_a\) is strongly stable. For \(C=C_A(d)\) denote them by \(c_a\); its slices are \(C_B(c_a)\).

We use [Caviglia–Sammartano, Proposition 3.2](https://arxiv.org/pdf/1903.08770v3#page=6):
\[
 \sum_{a=0}^b d_a\le\sum_{a=0}^b c_a\qquad (0\le b<e).
 \tag{2}
\]
In particular \(d_0\le c_0\) and for finite \(e\), \(d_{e-1}\ge c_{e-1}\). Here is a proof including the cap convention. Induct on the number of variables, simultaneously proving
\[
  \operatorname{length}(A/\mathfrak m_A J)\le
  \operatorname{length}(A/\mathfrak m_A C).
 \tag{3}
\]
The case of zero variables is immediate. The maximal ideal times a compressed ideal \(C_B(s)\) is another compressed ideal. Indeed in the first possible product degree, a monomial belongs precisely if its lex-largest immediate divisor does, and removing the last indexed variable present is order-preserving within one degree (ties allowed). All subsequent degrees belong. By (3) in \(B\), replacing each \(J_a\) by \(C_B(d_a)\) preserves the two inclusions between consecutive slices: the colength of \(\mathfrak m_B C_B(d_{a+1})\) is at least that of \(\mathfrak m_B J_{a+1}\), hence at least \(d_a\). The resulting ideal \(L\) is therefore strongly stable.

There cannot be indices \(a<b\) with \(d_a>c_a\) and \(d_b<c_b\). Otherwise choose admissible \(u\in C_a\setminus L_a\) and \(v\in L_b\setminus C_b\). Then \(ux^a\) has higher degree than \(vx^b\), or equal degree and larger lex order. In particular \(\deg u\ge\deg v+b-a\). Extend \(v\) in the earlier variables by \(b-a\) letters, filling the last available variable first within the caps. Such an extension \(v'\) exists by the degree bound. In the equal-degree comparison it is lexicographically at most \(u\): before the first earlier-variable disagreement, \(u\) and \(v\) agree, and at that disagreement \(u\) has larger exponent. From this coordinate onward there is enough capacity for the extension, and the greedy rule uses no more there than \(u\) does; if it uses the same increased amount then the subsequent coordinates must be full, forcing equality with \(u\). Thus \(v'\in L_a\) by strong stability, forcing \(u\in L_a\) by compression, a contradiction. Since total lengths agree this proves (2). Finally the slices of \(\mathfrak m_A J\) are \(\mathfrak m_B J_0,J_0,J_1,\ldots\), stopping at \(J_{e-2}\) in the finite case. Apply (3) in \(B\) and use \(C_B(c_0)\subseteq C_B(d_0)\) for the first slice, and (2) for the remaining sum. This proves (3).

## 3. Periodic slices

For a module \(M\) put \(P_A(M)=\sum_{i\ge0}\beta_i^A(M)z^i\), and compare all series coefficientwise. Put \(K_B=P_B(k)\). We first work with finite \(e\), writing
\[
 F=J_0,\quad G=J_{e-1},\quad f=d_0,\quad g=d_{e-1},
 \qquad h=(1-z^2)^{-1}.
\]
Tensor the minimal free resolution of \(k\) over \(B\) with the periodic resolution over \(k[x]/x^e\). The latter has basis shifts \(qe,qe+1\) at homological indices \(2q,2q+1\), respectively, with differentials alternating \(x,x^{e-1}\). This tensor product over the field resolves \(k\) over \(A\). After tensoring with \(J\), in each fixed total \(x\)-degree the vertical complex consists of:

* degree zero: \(F\) alone;
* degree \(qe+a,\ q\ge0,\ 1\le a\le e-1\): the injection \(J_{a-1}\to J_a\) ending at homological position \(2q\);
* degree \(qe,\ q\ge1\): the injection \(F\to G\) ending at position \(2q-1\).

The remaining \(B\)-resolution tensors with these complexes, so in each case one may replace the injection by its cokernel in the indicated position. The adjacent cokernels are killed by \(\mathfrak m_B\) and have total length \(f-g\). Thus
\[
 P_A(J)=P_B(F)+h\big[(f-g)K_B+zP_B(G/F)\big].
 \tag{4}
\]
Define \(E\) as the generating series of the ranks of
\(\operatorname{Tor}_i^B(F,k)\to\operatorname{Tor}_i^B(G,k)\).
The exact sequence gives
\(P_B(G/F)=P_B(G)+zP_B(F)-(1+z)E\). Hence
\[
 P_A(J)=h\big[P_B(F)+zP_B(G)+(f-g)K_B-z(1+z)E\big].
 \tag{5}
\]
If \(e=\infty\), use the ordinary two-term resolution in \(x\): one gets simply
\[
                  P_A(J)=P_B(F)+ f K_B .
 \tag{6}
\]
Given the theorem in \(B\), (6) proves it in \(A\). Indeed
\(P_B(F)\le P_B(C_B(f))\le P_B(C_B(c_0))+(c_0-f)K_B\)
by (2), the inclusion of compressed ideals, and a composition series of the finite quotient (each simple factor is \(k\) up to grading shift). This handles all infinite axes successively once the entirely finite case is established.


## 4. Splitting off the corners

Suppose now that all exponents are finite. Treat the whole block of equal largest exponents \(e\) at once. Let \(B_0\) be the ring on the strictly smaller exponents (possibly the field), and let
\[
 B_j=B_0[y_1,\ldots,y_j]/(y_1^e,\ldots,y_j^e),
 \quad 0\le j\le r,\qquad A=B_r.
\]
Use induction on the number of distinct exponents, starting at the field. Thus the theorem for sections in \(B_0\) is available. Put \(K=P_{B_0}(k)\); then \(P_{B_j}(k)=K/(1-z)^j\).

In the multigraded tensor product resolution used above, call a multidegree **pure** if its coordinates in \(B_0\) vanish and each remaining coordinate is a nonnegative multiple of \(e\). Write \(W_j(J)\) for the part of \(P_{B_j}(J)\) from pure multidegrees and \(Q_j=P_{B_j}-W_j\), evaluated on the indicated ideal. For \(j=0\), \(W_0(J)\) is 1 for the unit ideal and zero otherwise.

In the notation of (5), restriction to pure degrees leaves the degree-zero and multiple-of-\(e\) terms, but no adjacent cokernels. The exact sequence is multigraded. Consequently (5) holds for \(W\) with the length term deleted and \(E\) replaced by its pure part. On subtracting, we have
\[
 Q_j(J)\le h\left[Q_{j-1}(F)+zQ_{j-1}(G)
                         +(f-g)K/(1-z)^{j-1}\right].
 \tag{7}
\]
**For \(e\ge3\), equality holds for every compressed ideal.** To verify this, it suffices to show that in a nonpure multidegree the map defining \(E\) is zero for \(J=C_{B_j}(d)\). For a single earlier variable with cap \(b\le e\), the periodic resolution at total degree \(v>0\) gives two possible coefficient exponents: \(a-1,a\) if \(v=qb+a\) with \(1\le a<b\), or \(0,b-1\) if \(v=qb\); at \(v=0\) there is just 0. For a fixed multidegree the resulting tensor complex for a monomial ideal is the subcomplex on the corresponding admitted cube vertices, with differential increasing one exponent from its lower choice to its upper choice, with the usual tensor signs. When \(e\ge3\), a nonpure multidegree has an active coordinate of jump \(s<e-1\): either a variable with smaller cap, or a nonmultiple in the final block.

For a jump \(s<e-1\), lowering the higher endpoint in this coordinate on any vertex belonging to \(F\) gives a vertex in \(G\). Indeed in the full monomial the loss of \(s\) is more than compensated by appending \(y_j^{e-1}\), and \(J\) contains every admissible monomial of degree larger than any one of its members. Thus the inclusion of the \(F\)-complex into the \(G\)-complex is null-homotopic by lowering that coordinate on upper vertices and taking zero on lower ones, with the tensor sign. The identity follows from the one-axis contraction; cross terms cancel as usual. This proves equality in (7) for \(e>2\).

**Quadratic block convention.** If the largest exponent is 2 there are no smaller axes. Here \(G/F\) itself is killed by \(\mathfrak m_{B_{j-1}}\), so (4) reads
\[
 P_{B_j}(J)= P_{B_{j-1}}(F)+\frac{f-g}{1-z}P_{B_{j-1}}(k).
\]
Induct directly on \(j\): the bound on \(P(F)\) used after (6) costs at most \((c_0-f)P_{B_{j-1}}(k)\), and \((c_0-c_1)-(f-g)\ge c_0-f\) by (2). This proves the theorem when the largest exponent is 2. Thus in (7) and the remaining argument we always assume \(e\ge3\).

For a subset \(D\subseteq[j]\), let \(p_D=\prod_{i\in D}y_i^{e-1}\) and write \(\chi(D)=1\) if \(p_D\in J\), zero otherwise. The pure contribution is exactly
\[
 W_j(J)=\chi(\varnothing)+
 \sum_{\ell=1}^{j} h^\ell\!
   \sum_{D\subseteq[\ell-1]} z^{|D|+1}
                   \big(\chi(D\cup\{\ell\})-\chi(D)\big).
 \tag{8}
\]
In fact choose the nonempty set \(U\) of active axes in a pure multidegree, with \(\ell=\max U\) and degrees \(q_i e,\ q_i\ge1\) there. The coefficient monomial is \(p_V\) for \(V\subseteq U\), in homological position \(2\sum_{i\in U} q_i-|V|\). Compute first in direction \(\ell\). Since the transition is inclusion, the remaining complex is its cokernel, on \(V=D\cup\{\ell\}\) such that \(p_V\in J,\ p_D\notin J\). More explicitly projection onto this cokernel is a quasi-isomorphism, since its kernel consists of the identical two layers for the lower subcomplex with the identity between them. The residual differential is zero: adding any other available axis \(i<\ell\) gives \(p_{D\cup\{i\}}\in J\) by moving all \(e-1\) copies of the last letter to \(i\) using strong stability. For each such \(D,\ell\), summing over \(U\supseteq D\cup\{\ell\}\) inside \([\ell]\) and the positive \(q_i\) gives
\[
 z^{-|D|-1}(z^2h)^{|D|+1}(1+z^2h)^{\ell-1-|D|}
       =z^{|D|+1}h^\ell.
\]
The all-zero contribution is \(\chi(\varnothing)\), as required.


## 5. The weight comparison for tied powers

All comparisons below are coefficientwise as formal power series. In particular we will not multiply inequalities by \(1-z^2\). Write \(D(J)\) for the standard monomials of \(J\). For each fixed vector of \(y\)-exponents replace the \(B_0\)-monomials in \(D(J)\) on that fibre by the same number of first admissible \(B_0\)-monomials, in the order of the theorem. Call the resulting set \(\widehat D(J)\). We need not claim any stability for it. It keeps all slice lengths along the \(y\)'s and the presence or absence of every corner \(p_D\) (the empty \(B_0\)-word is first). It does not change a compressed standard set. Taking a slice in the \(y\)'s commutes with this convention.

For the \(d\)-th monomial \(a\) of \(B_0\), starting with \(d=1\), set
\[
 J_0^*(a)=Q_0(C_{B_0}(d))-Q_0(C_{B_0}(d-1)).
\]
Thus the sum over \(\widehat D(L)\) for an ideal \(L\) of \(B_0\) majorizes \(Q_0(L)\) by induction: the all-zero correction depends only on whether the colength is zero. Define weights recursively, with \(a\) an admissible monomial of \(B_{j-1}\), \(b=e-1\), \(T_j=K(1+z)^j\):
\[
 \begin{split}
 J_j^*(a,0)&=J_{j-1}^*(a)+T_{j-1},\\
 J_j^*(a,b)&=zJ_{j-1}^*(a)-T_{j-1},\\
 J_j^*(a,u)&=0\qquad (0<u<b).
 \end{split}
 \tag{9}
\]
Here \((a,u)=ay_j^u\). Repeated use of (7) gives
\[
 Q_j(L)\ \le\ h^j\sum_{a\in\widehat D(L)} J_j^*(a)
 \tag{10}
\]
for every strongly stable ideal of \(B_j\), with equality for compressed ideals, since \(h^{j-1}T_{j-1}=K/(1-z)^{j-1}\).

We bound the weights, including an extra unit at pure corners. Set \(\delta(a)=z^{|D|}\) for \(a=p_D\) and zero otherwise. Then
\[
 J_j^*(a)\ge -T_j+\delta(a),\qquad
 zJ_j^*(a)\le T_j-\delta(a).
 \tag{11}
\]
For \(j=0\) the successive inclusions of compressed ideals have quotient a copy of the residue field up to shift. The Tor exact sequence bounds their difference (smaller ideal minus larger) from below by \(-K\), and from above by the series with coefficient in degree \(i\) equal to \(\beta_{i+1}^{B_0}(k)\); multiplying the latter by \(z\) gives \(K-1\). These suffice for all but the first weight. For that one,
\(J_0^*(1)=(K-1)/z\)
since \(Q_0(B_0)=0\) and \(C_{B_0}(1)=\mathfrak m_{B_0}\). This also works for \(B_0=k\). Substituting (11) at \(j-1\) into (9) gives (11) at \(j\), and more precisely
\[
 J_j^*(a,0)\ge\delta(a),\qquad J_j^*(a,b)\le-\delta(a).
 \tag{12}
\]
Indeed the other two sides at these endpoints are obtained from \(zJ_j^*(a,0)=zJ_{j-1}^*(a)+zT_{j-1}\) and \(J_j^*(a,b)=zJ_{j-1}^*(a)-T_{j-1}\); at an interior digit (11) is immediate.

It remains to put (8) back. For \(0\le L\le r\) define
\[
 c_L=-(1-z^2)^L+z\sum_{a=0}^{L-1}(1-z^2)^a .
\]
In this paragraph the subscript of \(c_L\) indexes a polynomial, not a slice length. On writing \(\chi(D)=1-\mathbf1_{p_D\in\widehat D(J)}\), formula (8) takes the form
\[
 W_r(J)=1+h^r\!\sum_{p_D\in\widehat D(J)}
                   z^{|D|}c_{r-\max D},\qquad \max\varnothing=0.
 \tag{13}
\]
In fact the unique negative contribution for a nonempty \(D\) comes at \(\ell=\max D\), and the positive ones at all larger indices. For \(D=\varnothing\) the negative term comes from \(\chi(\varnothing)\). Crucially,
\[
              h^r c_L\ge -h^r,\qquad
              z h^r c_L\le h^r .
 \tag{14}
\]
The first follows from \(h^{r-L}\le h^r\) and the nonnegative remaining terms after multiplication. The second follows from \(1-zc_L=(1+z)(1-z^2)^L\).

For complete bookkeeping, fix a tail \(\tau\) of exponents of \(y_{j+1},\dots,y_r\), all either 0 or \(b\), and let \(t\) be its number of \(b\)'s. On \(B_j\)-monomials define
\[
 U_{j,\tau}(a)=h^r z^t J_j^*(a)+
 \begin{cases}
 h^r z^{|D|}c_{r-\max D} & (a,\tau)=p_D,\\
 0&\text{otherwise}.
 \end{cases}
\]
Thus for the empty tail, \(1+\sum_{\widehat D(J)}U_{r,\varnothing}\) bounds \(P_A(J)\) by (10),(13), with equality for \(C_A(d)\). For every \(j\ge1\),
\[
 U_{j,\tau}(a,0)\ge0,\qquad U_{j,\tau}(a,b)\le0,
 \qquad U_{j,\tau}(a,u)=0\quad(0<u<b).
 \tag{15}
\]
This follows from (12) in the absence of a corner. At a corner the first correction is at least \(-h^r z^t\delta(a)\) and the second at most \(h^r z^t\delta(a)\) by (14). These are exactly the available margins. Also, by (9), on the two endpoint slices the weights are respectively
\[
 U_{j-1,(0,\tau)}(a)+h^r z^t T_{j-1},\qquad
 U_{j-1,(b,\tau)}(a)-h^r z^t T_{j-1}.
 \tag{16}
\]
The corner term is unchanged by moving that digit into the tail.

Induct on \(j\) for every fixed tail, proving that the sum of \(U_{j,\tau}\) over \(\widehat D(L)\), for a strongly stable \(L\) of given colength in \(B_j\), is at most the sum for its compressed ideal. At \(j=0\) this is equality by the definition of \(\widehat D\). At \(j>0\) only the endpoint slices contribute. First replace each of those two by the compressed set of its own length: this can only increase the sum by (16) and induction, as the added constants see only the lengths. By (2) the initial slice of the full compressed ideal has at least as many standard monomials and the final slice has at most as many. All compressed standard sets in \(B_{j-1}\) are nested. Thus increasing the first length and decreasing the last to these new values can only increase the sum, by (15). The resulting endpoint sets are exactly those of the full compressed ideal. This completes the induction. Taking \(j=r\) proves the finite-exponent case and hence the theorem by §3. \(\square\)
