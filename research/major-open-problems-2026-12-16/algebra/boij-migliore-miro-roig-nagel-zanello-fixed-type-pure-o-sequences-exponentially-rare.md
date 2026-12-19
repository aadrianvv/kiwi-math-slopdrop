# Fixed-type pure \(O\)-sequences are exponentially rare outside codimension two

Let \(P_t^r(e)\) count the distinct pure \(O\)-sequences of codimension \(r\), socle degree \(e\), and type \(t\), and let \(L_{t,K}^r(e)\) count the distinct Hilbert vectors of standard graded Artinian level algebras with those same parameters over a field \(K\). Thus type is the last coordinate \(h_e\), not the number of representations of a vector.

**Theorem.** For every field \(K\) and fixed integers \(r\ge2,\ t\ge1\),
\[
\lim_{e\to\infty}\frac{P_t^r(e)}{L_{t,K}^r(e)}
=\begin{cases}1&r=2,\\0&r\ge3.\end{cases}
\]
For \(r=2\) the quotient is identically one where defined. For \(r\ge3\) the decay is exponential in \(e\), uniformly in \(K\). In fact it is still exponentially small for fixed \(r\ge3\) and any positive integer \(t=t(e)=o(e/\log e)\).

This answers the fixed-type question in [Boij–Migliore–Miró-Roig–Nagel–Zanello, *On the shape of a pure \(O\)-sequence*, Question 9.6(e), printed p. 68](https://arxiv.org/pdf/1003.3825#page=75). It does not answer the further question on that page in which both counts are summed over **all** types before taking the limit.

## 1. The setup and the binary exception

A pure vector has a pure monomial order ideal as a witness, determined by its \(t\) distinct maximal degree-\(e\) monomials. Consequently
\[
 P_t^r(e)\ \le\ \binom{\binom{e+r-1}{r-1}}{t}\ \le\ (e+r)^{(r-1)t}.
\tag{1}
\]
Counting witnesses here is only an upper bound on the number of vectors.

In codimension two, [BMMNZ Proposition 4.5, printed pp. 25–26](https://arxiv.org/pdf/1003.3825#page=33) shows that the binary level Hilbert vectors already coincide with the binary pure \(O\)-sequences: for infinite fields, their Hilbert–Burch construction replaces the presentation matrix by monomial entries with the same shifts. For finite \(K\), extend first to \(K(T)\), preserving all graded dimensions and the socle, then realize the resulting monomial order ideal over \(K\). For every fixed \(t\) these sets are nonempty for all sufficiently large \(e\) (take \(t\) distinct binary monomials of degree \(e\) using both variables, and all their divisors). In particular the parenthetical note in Question 9.6(e) saying that the type-one ratio is zero for all \(r>1\) needs the binary exception; a binary complete intersection has the Hilbert vector of a monomial complete intersection with the same generator degrees.

## 2. An exponential family of ternary Gorenstein vectors with a common pure-power annihilator

We construct, uniformly over every field, at least
\[
 B_e=\binom{M-3}{h-3},\qquad
 s=e+3,\quad M=\lfloor s/32\rfloor,\quad h=\lfloor M/2\rfloor
\tag{2}
\]
ternary standard graded Gorenstein vectors of socle degree \(e\), for large \(e\). They will have distinct vectors even after adding a common number to each relevant coordinate. The extra feature is that their annihilators all contain the same pure power \(x^A\), with \(A<5s/32\).

Put \(\epsilon=s\bmod 2\) and \(a_j=4j+\epsilon\), \(1\le j\le M\). Choose any \(h\) of these numbers including \(a_1,a_2,a_M\), and list them as \(b_1<\cdots<b_h\). Use \(2h+1\) positions in a line, with rung \(i\) consisting of positions \(i\) and \(2h+2-i\) for \(1\le i\le h\), and with middle position \(h+1\). Assign integers \(\rho_u\) to the positions as follows:
- In rung one, the left value is \(-b_1\) and the right value is \(C\).
- In rung \(i\ge2\), the negative value is \(-b_i\) and the positive value is \(b_{\min(i+1,h)}+2\), placing the negative value on the left for odd \(i\) and on the right for even \(i\).
- At the middle position use \(b_h+2\).

Here set \(q=2b_h-b_1-b_2+2h\), \(C=s-q\), and \(A=q/2\), independent of the chosen middle entries. The sum of the values other than \(C\) is \(q\), by telescoping the rung contributions, so \(\sum_u\rho_u=s\). Every value has parity \(s\bmod2\). Since \(b_h\le s/8+1\), \(b_1+b_2\ge12\), and \(h\le M\), we have \(q\le 5s/16-10\); in particular \(C\) is the largest value, \(C>b_h+2\) and \(2\le A<5s/32\) for large \(e\).

Take the alternating matrix on these \(2h+1\) positions with the following above-diagonal entries (the opposite entries are their negatives):
\[
 m_{u,u+1}=
 \begin{cases}
 x^{(\rho_u+\rho_{u+1})/2}&u\text{ odd},\\
 y^{(\rho_u+\rho_{u+1})/2}&u\text{ even},
 \end{cases}
 \qquad
 m_{i,\,2h+2-i}=z^{(\rho_i+\rho_{2h+2-i})/2}\quad(1\le i\le h),
\]
and all others zero. This is the chain and mirror pattern of [Buchsbaum–Eisenbud §6](https://www.researchgate.net/profile/David-Buchsbaum/publication/245239598_Algebra_Structures_for_Finite_Free_Resolutions_and_Some_Structure_Theorems_for_Ideals_of_Codimension_3/links/54651d120cf2052b509f2c55/Algebra-Structures-for-Finite-Free-Resolutions-and-Some-Structure-Theorems-for-Ideals-of-Codimension-3.pdf#page=35), with the indicated weights. Every displayed exponent is a positive integer. This holds along a rung since the magnitude of the negative entry is smaller than the positive entry; along a rail the signs alternate and \(b_{i+1}+2>b_{i+1}\) and \(b_{i+2}+2>b_i\), with the index capped at \(h\); at the middle \(b_h+2>b_h\), and at the outermost right edge \(C>b_2\).

The ideal \(I\) of maximal proper Pfaffians is \((x,y,z)\)-primary. To see the required pure powers, delete the last position. The leftmost remaining position has lost its mirror partner, so it must match with its chain neighbor. Then the rightmost remaining position has lost its mirror partner, so it also must match with its chain neighbor. Alternate the two ends: this is the unique perfect matching, consisting of the odd-start chain edges. Its Pfaffian is \(\pm x^{(s-\rho_{2h+1})/2}=\pm x^A\). Reflection and deletion of the first position give a pure power of \(y\). On deleting the middle position, the full mirror matching is the only term using just \(z\), so the corresponding Pfaffian is a nonzero pure power of \(z\) modulo \((x,y)\). Hence \(\sqrt I=(x,y,z)\). The unit matching coefficients also work in characteristic two.

By [Buchsbaum–Eisenbud Theorem 2.1(1) and Proposition 3.3](https://doi.org/10.2307/2373926), the graded Pfaffian complex resolves the quotient in this grade-three case. For clarity, its first shifts are \(g_u=(s-\rho_u)/2\), because a product in a Pfaffian missing position \(u\) uses each other position once; the middle shifts are \(s-g_u\), so the entries have degrees \(s-g_u-g_v\), and the last shift is \(s\). Thus, writing \(T\) for the Hilbert series variable,
\[
 (1-T)^3H(T)=1-\sum_u T^{(s-\rho_u)/2}+\sum_u T^{(s+\rho_u)/2}-T^s .
\tag{3}
\]
The grade-three quotient is Gorenstein, has embedding dimension three because all first shifts are at least \(A\ge2\), and has socle degree \(s-3=e\) by (3). All this uses weighted monomial entries defined over the prime field and does not rely on making a generic choice over \(K\).

To distinguish two choices, take the largest \(a_j\) present in just one; it is not one of \(a_1,a_2,a_M\). A variable chosen \(a_j\) contributes one \(-a_j\) and one \(a_j+2\) to the multiset of values \(\rho_u\); the latter occurs in its preceding rung. All other contributions are independent of the choice (including the repeated appearances of \(a_M+2\)). Its first term in the right side of (3) is \(-T^D\), where \(D=(s-a_j-2)/2\); the term from \(-a_j\) that lies below \(s/2\) has exponent \(D+1\). Since all \(a_j\) are four apart, every smaller variable \(a_j\) contributes later than \(D\). The right sides of (3) differ first at \(D\) by a coefficient \(\pm1\), so the Hilbert vectors themselves differ at \(D\) by \(\pm1\). The comparison coordinate always satisfies
\[
 7s/16-3/2\ \le\ D\ <s/2 .
\tag{4}
\]
Finally, \(B_e=\exp((\log 2)e/32+O(\log e))\) by the central binomial estimate: the bottom index \(h-3\) differs from \((M-3)/2\) by a bounded amount.

## 3. Exact type and codimension lifting without vector collisions

Use divided-power inverse systems, with monomial contraction decreasing the corresponding exponents with coefficient one (negative exponents give zero). Each quotient in §2 comes from a homogeneous inverse generator \(F(X,Y,Z)\) of degree \(e\). Since \(x^A\) annihilates it, every monomial of \(F\), and of every contraction of \(F\), has \(X\)-exponent less than \(A\). For any \(r\ge3\) first replace \(F\) by
\[
 F^*=F+\sum_{v=4}^{r} X_v^{[e]} .
\]
This adds \(r-3\) to each Hilbert coordinate from \(1\) through \(e-1\) and keeps the two endpoint coordinates one. Indeed, there each contraction order is positive, and ternary contractions and the extra-variable pure powers give independent outputs in disjoint monomial spans. The cap \(X<A\) persists and the embedding dimension is now \(r\).

For type \(t\), include alongside \(F^*\) the \(t-1\) top generators
\[
 X^{[e-j]}Y^{[j]},\qquad 0\le j\le t-2 .
\]
The list is empty for \(t=1\). The new generators are independent, and cannot span \(F^*\): its ternary part is concise and hence uses \(Z\). This homogeneous inverse module generates a standard graded Artinian level algebra of socle degree \(e\) and type exactly \(t\). Its embedding dimension remains \(r\), since the cyclic module from \(F^*\) already uses all \(r\) variables.

Assume \(t\le\lfloor e/4\rfloor\). At every comparison degree \(D\) in (4), the new generators contribute exactly the span of \(X^{[D-j]}Y^{[j]}\) for \(0\le j\le t-2\). All these occur by contracting \(x^{e-D}\), and all other degree-\(D\) outputs have that same shape; \(D\ge t-2\). Moreover \(D-(t-2)>5s/32>A\) for sufficiently large \(e\), by (4) and \(e=s-3\). The whole new span is therefore disjoint from the contracted outputs of \(F^*\), by the common \(X\)-exponent cap. The added contribution at every comparison degree is **exactly** \(t-1\), so no two of the \(B_e\) profiles coalesce on lifting. This proves \(L_{t,K}^r(e)\ge B_e\) for every \(r\ge3\) and \(1\le t\le\lfloor e/4\rfloor\), over the original field.

Combining this inequality with (1), the logarithm of the ratio is at most \((r-1)t\log(e+r)-(\log 2)e/32+O(\log e)\). The stated fixed-type and growing-type limits follow.

**Prior scope.** Stanley's [1978 Theorem 4.2](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf#page=12) classifies ternary Gorenstein Hilbert functions; the Pfaffian core above is an explicit special choice of the classical Buchsbaum–Eisenbud construction. BMMNZ Chapter 5 and the later [Migliore–Nagel–Zanello survey §4](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=14) count vectors primarily as codimension grows at fixed socle degree, not the fixed-codimension, fixed-type comparison here. The exact binary equality is prior. The new comparison uses an exponential subfamily of classical ternary vectors with a **common pure annihilator**, so the type lift adds a known constant at every coordinate needed to distinguish them.
