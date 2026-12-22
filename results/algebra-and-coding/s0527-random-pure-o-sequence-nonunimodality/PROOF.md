# Random pure O-sequences are not asymptotically unimodal in general

Research proof, 19 December 2026.

Fix a codimension parameter \(r\) and a type \(t\), and choose uniformly a set of \(t\) distinct degree-\(e\) monomials in \(r\) variables. Let \(P_{r,t}(e)\) be the probability that the rank vector of their divisor ideal is not unimodal. This is the sampling in [Boij–Migliore–Miró-Roig–Nagel–Zanello, Question 9.1(e), printed p.67](https://arxiv.org/pdf/1003.3825#page=74). Then:

1. In \(r=3\), \(P_{3,t}(e)=p_t+O_t(e^{-1})\) with an effectively computable rational \(p_t\). Moreover \(p_t>0\) if and only if a nonunimodal ternary pure \(O\)-sequence of type \(t\) exists at any socle degree. In the affirmative case \(p_t<1\). In particular \(p_t>0\) for every \(t\ge14\).
2. For every \(r\ge7,\ t\ge3\), \(\liminf_{e\to\infty}P_{r,t}(e)>0\). Also \(\liminf_{e\to\infty}P_{r,t}(e)>0\) for every \(r\ge3,\ t\ge14\). Thus the answer to the proposed vanishing in 9.1(e) is no, and depends on the number of variables even at fixed type three: in three variables every type-three pure \(O\)-sequence is unimodal by [Boyle (2012), as recorded in Migliore–Nagel–Zanello, Theorem 2.14](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=7).
3. For fixed \(t\) in exactly three variables, the number of distinct nonunimodal pure \(O\)-sequences of socle degree \(e\) is an effectively computable eventual quasipolynomial. It is eventually zero exactly when there are none at any degree; otherwise all its eventual residue polynomials have a common positive degree, given by a finite linear-rank formula below. This addresses the ternary case of Question 9.1(d) as well.

The type-14 existence input is BMMNZ's own [Example 3.10](https://arxiv.org/pdf/1003.3825#page=23); no new small-type ternary existence claim is made. Their [Question 9.6 census companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/algebra/boij-migliore-miro-roig-nagel-zanello-pure-o-sequence-fixed-rank-census.md) counts all distinct Hilbert vectors using a Presburger formula. The nonunimodal slice and positive-probability assertions here are different. Searches for the exact question, limiting proportions and fixed-type nonunimodal counts did not locate a prior result of this form. We do not assert existence of a limit for every \(r>3,t\) or provide evaluated constants for individual large types.

## 1. The ternary sign test is exact at all scales

Write the facets as cap vectors \(a_j\) with \(|a_j|=e\) and normalize \(u_{ji}=(a_{ji}+1)/E,\ E=e+r\). Each \(u_j\) belongs to the unit simplex \(\Delta_{r-1}\). For nonempty \(S\subseteq[t]\) and \(J\subseteq[r]\) set
\[
  \ell_{S,J}(u)=\sum_{i\in J}\min_{j\in S}u_{ji},\qquad
  \sigma_{S,J}=(-1)^{|S|+|J|+1}.
\]
Inclusion–exclusion on the boxes gives
\[
 (1-z)^r H(z)=\sum_{S\ne\varnothing,\,J}\sigma_{S,J}z^{E\ell_{S,J}},
 \tag{1}
\]
where \(H(z)=\sum_i h_i z^i\). Each exponent in (1) is an integer. In \(r=3\), define \(D_u(x)=\sum_{S,J}\sigma_{S,J}(x-\ell_{S,J})_+\). Expanding \((1-z)^{-2}\) in (1) gives the exact identity
\[
                    h_i-h_{i-1}=E D_u((i+1)/E).
 \tag{2}
\]
Out-of-range \(h_i\)'s are zero. Nonunimodality means a strictly negative first difference before a strictly positive one.

For a real tuple \(u\), let \(\mathcal N_t\) be the set for which \(D_u\) takes a negative value before a positive one. Its sign witnesses can be tested at two increasing knots. Indeed on a linear segment a negative value forces one negative endpoint and a positive value forces one positive endpoint. If both witnesses lie in the same segment with negative before positive, its left and right endpoints already work. If the segments differ, choose the respective endpoints; a common endpoint cannot carry the opposite signs. The endpoints zero and one can be included because all knots are in \([0,1]\) and \(D_u\) vanishes outside that interval. The latter follows either by cancellation in (1)'s inclusion–exclusion expression after the last knot, or from the box-slice expression in §3. Hence for lattice caps, the existence of the continuous sign witness is **exactly** the discrete event in (2), since all knots are multiples of \(1/E\). The extra indices \(i<0\), \(i=0\) or \(i>e\) cannot manufacture a negative-then-positive pair: the initial change is \(+1\), the final change is \(-h_e\), and all further differences are zero.

Subdivide the simplex product by the finite comparisons fixing the minima in (1), the ordering of the knots, and the signs of \(D_u\) evaluated at the knots. On each minimum and order cell the latter evaluations are linear, so this is a finite rational polyhedral subdivision. The event is a union of cells and is relatively open as a condition of strict signs at two fixed witness points. Rational polytope lattice counting, with boundaries comprising finitely many hyperplane pieces, gives
\[
 p_t=\frac{\operatorname{vol}_{2t}(\mathcal N_t)}
            {\operatorname{vol}_{2t}(\Delta_2^t)},\qquad
 P_{3,t}(e)=p_t+O_t(E^{-1}).
\]
Here volume uses the affine coordinates obtained by dropping the last coordinate of each row. Counting only positive cap integers \(a_{ji}+1\) excludes a boundary layer of \(O_t(E^{2t-1})\) points; removing repetitions of rows also fits in this bound. Ordering a distinct facet set multiplies both counts by \(t!\). This proves the claimed formula and effective rationality.

If some ternary nonunimodal vector exists, its normalized tuple is a strict sign witness by (2), so it has a whole open neighborhood of witnesses and \(p_t>0\). Conversely, a witness neighborhood contains permitted distinct integer tuples for every sufficiently large \(E\). Inserting duplicated rows in a real witness does not change the box union, hence does not change \(D_u\); slightly perturb the duplicates inside the simplex to be distinct without losing strict signs. BMMNZ Example 3.10 therefore implies \(p_t>0\) for every fixed \(t\ge14\).

For completeness there is an open neighborhood of unimodal configurations for each \(t\). Start with all rows equal to \((1/3,1/3,1/3)\). The single-box \(D\) is strictly positive on \((0,1/2)\), strictly negative on \((1/2,1)\), and has slope \(-2\) on \([0.4,0.6]\). In a sufficiently small neighborhood, the latter interval still has every single-coordinate knot to its left and every pair-coordinate knot to its right, so the slope there stays \(-2\). Uniform continuity keeps the strict signs on \([1/4,0.4]\) and \([0.6,3/4]\). Below \(1/4\) the function is exactly \(x\), all positive knots being higher. Above \(3/4\) it cannot be positive: the sum of any two caps in any box is below \(3/4\), so downward diagonal translation sends any higher level section into a lower one (all coordinates stay nonnegative) and preserves its area. The union's slice density is nonincreasing there. Thus these nearby configurations are unimodal and \(p_t<1\).

## 2. Distinct ternary Hilbert vectors

For fixed \(t\), the exact event in (2) is Presburger in the integer caps: evaluate the two sign witnesses at integer knots, where all minima, positive parts and comparisons are piecewise linear. Equality of two Hilbert vectors is also Presburger by sorting and grouping the bounded number of labeled exponents in (1) and comparing their net integer coefficients. Count the lexicographically least permitted cap tuple for each distinct nonunimodal vector by [Woods's Presburger counting theorem, Theorem 1.10](https://arxiv.org/pdf/1211.0020#page=3), as in the all-vector census. Requiring exactly three participating variables is one more finite linear condition. This yields an effective eventual quasipolynomial in \(e\).

The degree can alternatively be read directly. On each full-dimensional open cell of the above subdivision lying in \(\mathcal N_t\), list the increasing active exponents in (1), after grouping tied exponents and deleting zero coefficients. Their ordered signs and coefficients are fixed throughout the cell. The list is an affine-linear map of the caps, restricted to the row-sum affine space; let its rank be \(R_C\) there. The common eventual degree, if the set is nonempty, is
\[
                        \max_{C\subset\mathcal N_t} R_C .
\]
Indeed on one such cell, an affine box of side proportional to \(E\) in the integer free row-coordinates contains \(\Omega(E^{R_C})\) distinct exponent lists: vary \(R_C\) free coordinates corresponding to linearly independent columns and fix the others at nearby integers. This works for every sufficiently large \(E\). Conversely \(R_C\) independent integer output coordinates determine the whole affine image, giving \(O(E^{R_C})\) lists. A lower-dimensional nonunimodal cell adjoins a full-dimensional nonunimodal chamber, because the two strict sign witnesses persist. Every active exponent on the lower-dimensional cell is a restriction of some active exponent in the adjoining chamber: its tied block has nonzero net coefficient, so at least one of its split blocks in the chamber has nonzero coefficient. Thus it cannot increase the maximum rank. A nonunimodal chamber has positive rank, since a constant exponent form on the row-sum affine space must have equal \(0/1\) coefficients in each row; at most three coordinates are used in each sum, so its only possible constant values are \(0,1\), and knots only at zero and one do not allow the strict sign switch. This proves the degree assertion, including uniformity across eventual residue classes. The empty case is identically zero by §1.

## 3. Robust witnesses in higher dimension

For real caps \(u\), let \(g_u(x)\) be the density of the pushforward of ordinary Lebesgue measure on the union of anchored boxes \([0,u_j]\) by \(x=x_1+\cdots+x_r\). Integration over a single box and inclusion–exclusion give
\[
       g'_u(x)=\frac{1}{(r-2)!}
                 \sum_{S,J}\sigma_{S,J}\,(x-\ell_{S,J}(u))_+^{r-2}
       \qquad (r\ge3).
 \tag{3}
\]
Formula (1) and the binomial coefficient expansion of \((1-z)^{-(r-1)}\) give uniform convergence of the normalized first differences to (3) at \(i/E\), with error \(O_{r,t}(E^{-1})\) after dividing by \(E^{r-2}\). For a term whose knot equals \(i/E\), any endpoint error is also at most this order, since \(r\ge3\). Consequently any strict negative-then-positive witness in (3) persists on an open neighborhood of cap tuples and implies a positive limiting lower probability for the discrete event, by lattice sampling in that neighborhood.

Appending common small positive caps to all boxes increases the dimension while preserving such a witness: scale the old caps uniformly to leave the required total mass, and take a Cartesian product with the small common box in the added coordinates. The slice density is convolution with the interval indicators of the new caps; its derivative is averaged over shifts of size at most their total. After dividing by their product, these averages converge to the old derivative at the two fixed test points as the total tends to zero. Similarly duplicating and perturbing rows preserves strict signs while increasing type. Applied to the ternary witness this proves the second assertion of part 2.

There is also a type-three witness in dimension seven. Use two long coordinates and five short coordinates. Let \(c>0\) tend to zero, put \(b=0.331,\ a=1-b-5c,\ s=\sqrt{232\,c^5}\), and take three caps
\[
 A=(a,b,c,c,c,c,c),\quad B=(b,a,c,c,c,c,c),\quad
 Q=(s,s,(1-2s)/5,(1-2s)/5,(1-2s)/5,(1-2s)/5,(1-2s)/5).
\]
At \(x=13/20\) and \(y=33/50\) both \(A\) and \(B\) have constant slice density locally, because \(b+5c<x<y<a\) for small \(c\). Their intersection \(C=(b,b,c,c,c,c,c)\) has density derivative \(-c^5\) at both: the density for the first two intervals has derivative \(-1\) throughout \((b,2b)\), and all relevant shifts from the five short intervals stay in this range. The intersections of \(Q\) with either long box end below \(x\) (their total caps are at most \(2s+5c\)). The derivative of the \(Q\) density divided by \(s^2\) converges at the two test points to the derivative for five intervals of length \(1/5\). By (3) for that one box these derivatives are \(-13/3000\) and \(-533/125000\). Thus the derivative of the three-box union divided by \(c^5\) tends respectively to \(1-232\cdot13/3000<0\) and \(1-232\cdot533/125000>0\). Choosing one sufficiently small fixed \(c>0\) gives the required open witness. Appending common short caps and duplicating then perturbing rows proves the first assertion of part 2.
