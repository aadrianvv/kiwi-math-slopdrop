# Ambient Jordan regularity does not guarantee a Frobenius endpoint limit

Research draft, December 18, 2026. This is the sharp sampling-regularity companion to [the rational-sheet edge law](frobenius-endpoint-resonant-sheets.md), not a separate conjecture claim.

Let \(d\ge2\). Sample primitive positive tuples \(A=(a_1,\ldots,a_d,m)\) uniformly in \(T\mathcal D\), let \(G(A)\) be their Frobenius number and \(P(A)=(m\prod_i a_i)^{1/d}\). Even for bounded ambient Jordan-measurable \(\mathcal D\) of positive volume, compactly inside the positive orthant, the limit
\[
          \lim_{T\to\infty}T^{d-1}
                \mathbb P\!\left(G/P>\tfrac12 T^{1-1/d}\right)
\]
need not exist. The same assertion holds with \(G\) replaced by \(G+m+\sum_i a_i\), and the construction works on integer \(T\) subsequences.

Fix \(r=1/2\). Choose a compact positive-coordinate box \(\mathcal D_0\) of positive volume disjoint from the sheet rectangle
\[
          B=\{(s,\ldots,s,z):\ 1/4\le s\le 1/2,\ 1\le z\le3/2\}.
\]
For example \(\mathcal D_0=[2,3]^{d+1}\) works. Split the primes into two infinite sets \(\mathcal P_1,\mathcal P_2\), and form \(\mathcal D\) by adjoining to \(\mathcal D_0\) the points of \(B\) with \(s\) rational having reduced denominator in \(\mathcal P_1\). This is bounded ambient Jordan measurable, because the extra points and their closure lie in the compact two-dimensional sheet \(B\) of zero ambient measure. Its volume equals \(|\mathcal D_0|\). If \(T\) is a prime, every sampled \(s=a_1/T\) in the displayed interval has reduced denominator \(T\), since \(0<a_1<T\). Thus the sheet rectangle supplies all tuples \((a,\ldots,a,m)\) in those size intervals along \(\mathcal P_1\) and none along \(\mathcal P_2\). The primitive portion in the former has asymptotic count \(T^2 |[1/4,1/2]|\ |[1,3/2]|/\zeta(2)\) by the elementary coprime-pair count of §1. For each such tuple \(G=am-a-m\), so \(G/(P T^{1-1/d})=(m/T)^{1-1/d}+O(T^{-1})>r\) for large \(T\); all are in the tail. The denominator's leading full-dimensional term is the same in both subsequences. Meanwhile the box \(\mathcal D_0\) contributes its own convergent coefficient by the [sheet-law theorem](frobenius-endpoint-resonant-sheets.md). The two scaled tail limits consequently differ by a strictly positive number. This shows why an ambient-Jordan hypothesis cannot replace sheet regularity at the endpoint.
