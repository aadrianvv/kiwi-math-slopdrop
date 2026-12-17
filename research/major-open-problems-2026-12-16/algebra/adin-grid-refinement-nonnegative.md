# One nontrivial grid refinement makes the long cubical h-vector nonnegative

17 December 2026. Research draft, independently proof-checked. This addresses uniform refinements separately from the unsubdivided Adin conjecture.

Let X be any finite nonempty pure d-dimensional cubical complex with embedded cubes, common-face intersections and cubical face identifications, Cohen–Macaulay over a field k. For an integer m>=2, let X^[m] be the compatible m-by-...-by-m grid subdivision of every cube; the subdivisions agree on glued faces. Then the long Adin h-vector of X^[m] is nonnegative. In particular this holds after a single cubical barycentric subdivision of any such X (m=2, also called the interval-poset subdivision). No nonnegativity of the original long h-vector is assumed, and none is asserted by this theorem.

## 1. Exact transform and the endpoint budgets

Use degree d for the short polynomial S(t) of X and degree d+1 for its long polynomial H(t). Write h_i^{long} for coefficients of H. They satisfy
\[
 h_0^{\rm long}=2^d,\quad h_{d+1}^{\rm long}=(-2)^d\widetilde\chi(X),
 \quad h_i^{\rm long}+h_{i+1}^{\rm long}=S_i\ (0\le i\le d).
\]
Put \(b=(m-1)/2\), \(A=1+b(1+t)\), \(B=t+b(1+t)\), and \(P_j=A^{d-j}B^j\). The short polynomial after subdivision is
\[
 S^{[m]}(t)=\sum_{j=0}^d S_j P_j(t).
\tag{1}
\]
Indeed, an old i-cube is the minimal carrier of exactly \(((m-1)+mx)^i\) in the new f-polynomial (an internal grid vertex has m-1 choices and an open interval has m). Insert \(x=2t/(1-t)\), multiply by \((1-t)^d\), and invert the original short/f substitution. This gives (1), equivalently \(A^d S(B/A)\), exact prior in Athanasiadis's Example 4.9, equation (4.7).

The Hetyei vertex-link sum formula \(S=\sum_v h(\operatorname{lk}_Xv,t)\) gives \(S_j\ge0\) by CM; the first endpoint satisfies \(S_0=f_0\ge2^d\) since a top cube is embedded. The last endpoint satisfies
\[
 S_d=\sum_v\dim_k\widetilde H_{d-1}(\operatorname{lk}_X v;k)
 \ \ge\ 2^d\dim_k\widetilde H_d(X;k)=:2^d\beta.
\tag{2}
\]
This is also the exact top budget in [Athanasiadis 2012, Theorem 1.1 and Corollary 1.2](https://arxiv.org/abs/1105.3148) with its cubical minimum atom count, equivalently the original penultimate long h-entry is nonnegative. Here is a direct proof for ordinary cubical complexes, including the factor \(2^d\). Regard \(H_d(X;k)\) as the cubical top-cycle subspace of \(k^{f_d}\), and select \(\beta\) coordinate pivots, i.e. d-cubes on which projection from the cycle space is an isomorphism. Let \(\Delta\) be the barycentric subdivision and \(\Delta'\) the order subcomplex retaining the barycenters of all positive-dimensional faces only. The relative simplicial chains of \((\Delta,\Delta')\) split by the original vertex \(v\) in the flag; any such flag has exactly one original vertex. The summand for v is the shifted augmented chain complex of \(\operatorname{lk}_\Delta(v)\), which is the barycentric subdivision of the original vertex link. In particular a cubical top cycle, subdivided into its signed flags, maps to a direct sum of local top cycles. Its local chain at v includes the flags through v of exactly the incident top cubes; for distinct such cubes these are disjoint nonempty flag sets and each orientation coefficient is ±1. Thus the projection to this local top cycle space has rank at least the number of pivot cubes incident to v. There is no quotient by higher boundaries, since all the links have dimension d-1. Each pivot cube is incident to \(2^d\) vertices; summing proves (2).

The two long endpoints of the refined complex are still \(2^d\) and \(2^d\beta\): Euler characteristic is unchanged by subdivision, and CM gives \(\widetilde\chi(X)=(-1)^d\beta\).

## 2. Alternating prefixes up to the center

**Lemma.** For \(0\le k\le (d-1)/2\) and every \(0\le j\le d\), the formal-series coefficient
\(R_{k,j}=[t^k]P_j/(1+t)\) is nonnegative. If \(k\) is even, \(R_{k,0}\ge1\).

Indeed,
\[
 I_j:=\frac{P_j-t^j}{1+t}
 =b\left[\sum_{a=0}^{d-j-1}A^aB^j+
          \sum_{a=0}^{j-1}B^{j-1-a}t^a\right].
\tag{4}
\]
Both sums are understood to be empty if their upper limits are negative. This is nonnegative coefficientwise and increases with b>=0. The remaining contribution to \(R_{k,j}\) is zero for \(k<j\) and \((-1)^{k-j}\) otherwise. It suffices to prove \([t^k]I_j\ge1\) when \(\ell=k-j\ge1\), and it is enough to use \(b=1/2\).

In the first sum use the term \(\tfrac12 A^{d-j-1}B^j\), its degree-\(\ell\) term from A and the top-degree term from B. Since \(d-1\ge2k\), \(d-j-1\ge2\ell+j\). The resulting lower bound is
\[
\frac12\binom{d-j-1}{\ell}2^{-\ell}(3/2)^{d-1-k+j}
 \ \ge\ \frac12\binom{2\ell}{\ell}(3/4)^\ell(3/2)^{2j}.
\]
For \(\ell\ge2\) the last quantity is at least \(27/16>1\): its \(\ell\)-factor is increasing and the value at \(\ell=2,j=0\) is \(27/16\). For \(\ell=1,j\ge1\) it is also at least \(27/16\). For the only exceptional \(\ell=1,j=0\), \(k=1\) forces \(d\ge3\); the two terms \(\tfrac12(A+A^2)\) in (4) already have degree-one coefficient \(1\). This proves the first assertion. For even \(k\) and \(j=0\), the remaining alternating contribution is \(+1\), proving the last assertion.

## 3. Left and right gluing

The original d=0 case is trivial, so assume d>=1. Endpoints of the refined long polynomial are nonnegative, as noted in §1. For \(1\le i\le d\) with \(i\le(d+1)/2\), use the recurrence forward from the constant endpoint:
\[
 h_i^{\rm long}(X^{[m]})=(-1)^i2^d+\sum_j S_j R_{i-1,j}.
\]
The lemma makes every summand nonnegative; if the baseline is negative, \(i-1\) is even and its term \(j=0\) pays by \(R_{i-1,0}\ge1\) and \(S_0\ge2^d\).

For \(i\ge(d+1)/2\), use the recurrence backward from \(2^d\beta\):
\[
 h_i^{\rm long}(X^{[m]})=(-1)^{d+1-i}2^d\beta+\sum_j S_j R_{d-i,d-j}.
\]
The index reversal is exact, since \(t^d P_j(1/t)=P_{d-j}(t)\). The same lemma applies; when the baseline is negative, \(d-i\) is even and the term \(j=d\) pays by (2). The two sides cover all interior indices, without needing either endpoint of an alternating sum beyond the center.

## 4. Exact comparison

[Christos A. Athanasiadis, Cubical subdivisions and local h-vectors](https://arxiv.org/pdf/1007.3154#page=13), Example 4.9 and equation (4.7), gives (1) exactly for all m, and identifies m=2 with the cubical barycentric subdivision of a cubical complex. Proposition 6.3 and Theorem 6.6 of that paper give the long grid local term \((m-1)^i t(1+t)^{i-1}\) on an i-cube (use the short local \((m-1)^i(1+t)^i\) of Example 4.9). Thus coefficientwise monotonicity for these refinements is a prior consequence when links are CM; it does not give absolute nonnegativity without the original Adin inequality. [Christina Savvidou, Face numbers of cubical barycentric subdivisions](https://arxiv.org/pdf/1005.4156), Theorem 4.1 and Corollary 4.2, gives a nonnegative long-to-long transform and hence preservation if the original entries were nonnegative; Corollary 4.5 gives eventual positivity after arbitrarily many iterations under the appropriate Euler sign. The new statement here is unconditional under CM after the very first bisection, from short positivity and the exact two endpoint budgets. Neither arbitrary geometric subdivisions nor the unsubdivided CM conjecture is claimed.
