# A nonunimodal pure socle-four Hilbert vector in thirteen variables

Research draft, 19 December 2026. Independently checked and re-enumerated; no external peer review.

**Result.** The minimum codimension admitting a nonunimodal pure \(O\)-sequence of socle degree four is at most \(13\). Specifically, the vector
\[
                            (1,13,66,65,66)
\]
is pure. For every \(r\ge13\) this gives \((1,r,r+53,r+52,r+53)\). The construction is combinatorial and holds over every field.

This gives partial progress on [Migliore–Nagel–Zanello, *Pure \(O\)-Sequences: Known Results, Applications, and Open Problems*, §5, Question 4](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=16), asking for the exact least codimension. Their Example 2.10, from [Boij–Migliore–Miró-Roig–Nagel–Zanello, *On the shape of a pure \(O\)-sequence*, Example 3.8](https://arxiv.org/pdf/1003.3825#page=20), exhibits \((1,49,81,79,81)\) by adjoining eleven squarefree degree-four generators on disjoint variable sets to a five-variable full core. Our overlap is arranged by a resolvable affine-plane packing, and leaves room for one further repeated-variable generator. Boyle’s degree-four result in [the same survey, Theorem 2.11(b)](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=5) gives the lower bound \(5\), so the conclusion here is the narrowed interval \([5,13]\), not an exact minimum. Targeted searches did not locate a published smaller bound; this is unrelated to the known sharp codimension thirteen for nonunimodal *Gorenstein* quartic Hilbert vectors.

**Construction.** Use five core variables \(a,b,c,d,w\), and eight variables \(u_P\) indexed by \(P\in\mathbb F_3^2\setminus\{0\}\). Define the pure order ideal by taking all divisors of the degree-four monomials listed below. All generators are distinct, so each is maximal.

1. Take every degree-four monomial in the core variables with \(w\)-exponent at most one. These give \(14\) degree-two divisors, \(30\) degree-three divisors and \(55\) generators: in each degree \(j=2,3,4\), the count is \(\binom{j+3}{3}+\binom{j+2}{3}\). Every monomial counted extends to a degree-four core monomial, for example by multiplying by a power of \(a\).
2. In the affine plane \(\mathbb F_3^2\), use the two lines not through \(0\) in each of the vertical, horizontal and slope-one directions. For each of these six lines \(L\), take the product of its three \(u_P\) times the core variable \(a,b,c\) respectively for its direction. These six squarefree degree-four generators meet the support of any core generator in at most one variable. Distinct generators in the same direction share only their core variable, and in different directions they share at most one point of the plane. Thus their degree-two and degree-three divisors are all new within this step, contributing \(36,24,6\) in degrees \(2,3,4\).
3. The four lines through \(0\) give four disjoint pairs \(\{P,Q\}\) of nonzero points. Add \(u_P^2u_Q^2\) for each pair. The pair \(u_Pu_Q\) was not used in step 2, since the unique line through \(P,Q\) passes through \(0\); the squares are also new, and different pairs are disjoint. The contributions are \(12,8,4\).
4. Take \(P=(1,0)\), \(Q=(0,1)\). Their line is the unused slope-minus-one direction and does not pass through \(0\). Add \(w^2u_Pu_Q\). Its four quadratic divisors \(w^2,wu_P,wu_Q,u_Pu_Q\) are new: \(w^2\) was excluded from the core, \(w\) was not a line colour, and \(u_Pu_Q\) is neither a selected-line pair nor a through-origin pair. Its three cubic divisors are likewise new, with contribution \(4,3,1\).

Thus the degree-two through degree-four totals are \(14+36+12+4=66\), \(30+24+8+3=65\), and \(55+6+4+1=66\). All thirteen variables occur. For the larger-codimension family, adjoin one fourth power for each new variable, adding one entry in every positive degree and leaving all mixed divisors unchanged.

