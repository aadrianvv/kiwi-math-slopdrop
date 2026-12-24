# Bessenrodt–Bowman 10.3: the complete finite small-index range

**Finite lemma.** For every integer \(10\le n\le64\), there is a self-conjugate partition \(D\vdash n\) whose symmetric square contains every irreducible type except possibly sign, and whose exterior square contains every type except \((n),(n-1,1),(n-2,2)\) and possibly sign. Exactly one half contains sign. A single fixed \(D\) works for each \(n\), as required by the simultaneous clause of [Bessenrodt–Bowman, Conjecture 10.3](https://arxiv.org/pdf/2202.03066#page=33).

This is the bounded character calculation only. It fills the entire small-index range in a program using OpenAI's parity-compatible index \(M\), but it does not cover every degree \(n\ge65\); intermediate index bounds need a different argument. [OpenAI, *Universal Tensor Squares for Symmetric Groups*, §7 and Appendix B](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=29) previously verified all these sizes for the ordinary square, using the underlying recurrence. The trace recurrence below adds the actual flip condition; ordinary universal occurrence alone does not imply it.

## Exact kernel

Let \(p_\pi\) be the power-sum basis, \(z_\pi=\prod_j j^{m_j}m_j!\), and \(\pi^{[2]}\) be the cycle type obtained by replacing each even part \(2j\) by two \(j\)'s and keeping every odd part. The ordinary multiplicity \(g_\nu\) and flip trace \(t_\nu\) for the square of \(S^D\) are the Schur coefficients of
\[
 G=\sum_{\pi\vdash n}\frac{\chi^D(\pi)^2}{z_\pi}p_\pi,\qquad
 T=\sum_{\pi\vdash n}\frac{\chi^D(\pi^{[2]})}{z_\pi}p_\pi.
\]
Indeed \(\operatorname{tr}[(\rho(g)\otimes\rho(g))F]=\operatorname{tr}\rho(g)^2\) for the tensor flip \(F\); then apply the character inner product. The required multiplicities are the nonnegative integers \((g_\nu\pm t_\nu)/2\).

Let \(R_j\) be the signed border-strip addition matrix for multiplication by \(p_j\), and \(\chi_v(\pi)=\sum_\lambda v_\lambda\chi^\lambda(\pi)\). Recursing on \(\pi\) by selecting its parts in descending order and simultaneously carrying vectors \(v,w\), the Murnaghan–Nakayama rule gives the updates
\[
 v\longmapsto R_j^\top v,\qquad
 w\longmapsto
 \begin{cases}
 R_j^\top w&j\ \text{odd},\\
 (R_{j/2}^\top)^2w&j\ \text{even}.
 \end{cases}
\]
The two output vectors are in both cases raised by \(R_j\), because the outside characteristic is \(p_\pi\), not \(p_{\pi^{[2]}}\). The counter recording earlier parts equal to the current upper bound gives the extra inverse \(1/[j(e+1)]\) when the \((e+1)\)-st copy of \(j\) is selected. More explicitly, on a branch whose remaining size is \(s\) and cap is \(k\ge2\), the all-ones term is \(d_s(d_s^\top v)^2/s!\) and \(d_s(d_s^\top w)/s!\), where \(d_s\) is the vector of ordinary dimensions. The branch selecting next largest \(j\ge2\) recurses on \((s-j,j)\) with new counter \(e+1\) if \(j=k\), else \(1\), and raises and multiplies the outputs as above. Summing these disjoint cases reproduces \(G,T\) by induction, starting at \(s=k=n\), \(e=0\), \(v=w=[D]\). The convention \(d_0=1\) handles size zero.

The beta-set implementation pads a partition to length 64: its beads are \(64+\lambda_i-i\), \(1\le i\le64\). Moving a bead \(j\) places right to a hole adds a strip with sign \((-1)^{\#\{\text{strictly intervening beads}\}}\); the reverse move removes it. All sites are in the indicated 128-bit window when the degree is at most 64. The value of an inverse was computed in \(\mathbb F_p\) with \(p>64\); every factorial and cycle size in the denominators is invertible. Nonzero residues of \(g_\nu\pm t_\nu\) certify genuine positive integer multiplicities, so no Chinese remainder bound or probabilistic inference is needed. A second prime on the same candidate is used only if one or more tests in the first modulus do not certify positivity.

The only omissions in the exterior tests are indeed absent: by the multiplicity-free Pieri restriction of \(S^D\) to \(S_{n-j}\times S_j\) for \(0\le j\le2\), no exterior square invariant occurs on that subgroup. But \((n-j,j)\) has such an invariant in its restriction, since it is in the corresponding induced trivial module. The self-conjugacy of \(D\) ensures the ordinary sign multiplicity is exactly one, so testing either sign there is enough. Thus the exact status of the exceptional labels does not depend on inferred integer zeros from modular arithmetic.

## Reproducibility

The [standalone JavaScript verifier](kronecker-refined-hstz-finite-verifier.md) produces the labels below and includes an independent small-degree exact oracle. It uses exact-integer Number arithmetic: products of residues, even after adding one residue, are strictly below \(2^{53}\), and both primes are tested by trial division. The self-conjugate search enumerates the distinct odd diagonal hook sizes; floating scores choose only the search order, not whether a candidate passes, and the witness table can replace that order completely. The [cached replay](kronecker-refined-hstz-finite-fast.md) for the largest degrees stores the signed beta-edges, without changing any recursion. Every ordinary and trace coefficient for every output in each degree \(10\le n\le16\) agreed with a separate direct Young-diagram rim-strip enumeration with BigInt arithmetic.

There are 55 checked degrees and 12,308,042 output partitions in total. Starting from the two requirements per partition, each degree excludes the three forbidden exterior occurrences and exactly one of the two sign occurrences, for \(2\cdot12{,}308{,}042-4\cdot55=24{,}615{,}864\) actual required signed occurrences. Modulus \(67108859\) certified all of them except one requested flip sign at output \((23,18,9,6,5,2,1)\) in degree 64. Modulus \(67108837\) certified the remaining occurrence for the same degree-64 source. No failed residue was treated as a failed representation-theoretic occurrence.

## Checked witness table

| \(n\) | partitions of \(n\) | row lengths of \(D\) |
|---:|---:|---|
| 10 | 42 | (4,3,2,1) |
| 11 | 56 | (4,3,3,1) |
| 12 | 77 | (5,3,2,1,1) |
| 13 | 101 | (5,3,3,1,1) |
| 14 | 135 | (5,4,2,2,1) |
| 15 | 176 | (5,4,3,2,1) |
| 16 | 231 | (6,4,2,2,1,1) |
| 17 | 297 | (6,4,3,2,1,1) |
| 18 | 385 | (7,4,2,2,1,1,1) |
| 19 | 490 | (6,5,3,2,2,1) |
| 20 | 627 | (7,5,2,2,2,1,1) |
| 21 | 792 | (7,5,3,2,2,1,1) |
| 22 | 1002 | (6,5,4,4,2,1) |
| 23 | 1255 | (7,5,4,3,2,1,1) |
| 24 | 1575 | (7,5,4,4,2,1,1) |
| 25 | 1958 | (8,5,4,3,2,1,1,1) |
| 26 | 2436 | (7,6,4,4,2,2,1) |
| 27 | 3010 | (8,6,4,3,2,2,1,1) |
| 28 | 3718 | (7,6,5,4,3,2,1) |
| 29 | 4565 | (8,6,5,3,3,2,1,1) |
| 30 | 5604 | (8,6,5,4,3,2,1,1) |
| 31 | 6842 | (9,6,5,3,3,2,1,1,1) |
| 32 | 8349 | (9,6,5,4,3,2,1,1,1) |
| 33 | 10143 | (9,7,5,3,3,2,2,1,1) |
| 34 | 12310 | (9,7,5,4,3,2,2,1,1) |
| 35 | 14883 | (10,7,5,3,3,2,2,1,1,1) |
| 36 | 17977 | (9,7,6,4,3,3,2,1,1) |
| 37 | 21637 | (10,7,6,3,3,3,2,1,1,1) |
| 38 | 26015 | (9,7,6,5,4,3,2,1,1) |
| 39 | 31185 | (9,7,6,5,5,3,2,1,1) |
| 40 | 37338 | (10,7,6,5,4,3,2,1,1,1) |
| 41 | 44583 | (10,7,6,5,5,3,2,1,1,1) |
| 42 | 53174 | (10,8,6,5,4,3,2,2,1,1) |
| 43 | 63261 | (10,8,6,5,5,3,2,2,1,1) |
| 44 | 75175 | (11,8,6,5,4,3,2,2,1,1,1) |
| 45 | 89134 | (10,8,7,5,5,3,3,2,1,1) |
| 46 | 105558 | (11,8,7,5,4,3,3,2,1,1,1) |
| 47 | 124754 | (10,8,7,6,5,4,3,2,1,1) |
| 48 | 147273 | (11,9,7,5,4,3,3,2,2,1,1) |
| 49 | 173525 | (11,8,7,6,5,4,3,2,1,1,1) |
| 50 | 204226 | (11,9,7,6,4,4,3,2,2,1,1) |
| 51 | 239943 | (11,9,7,6,5,4,3,2,2,1,1) |
| 52 | 281589 | (12,9,7,6,4,4,3,2,2,1,1,1) |
| 53 | 329931 | (12,9,7,6,5,4,3,2,2,1,1,1) |
| 54 | 386155 | (12,9,8,6,4,4,3,3,2,1,1,1) |
| 55 | 451276 | (12,9,8,6,5,4,3,3,2,1,1,1) |
| 56 | 526823 | (12,10,8,6,4,4,3,3,2,2,1,1) |
| 57 | 614154 | (12,10,8,6,5,4,3,3,2,2,1,1) |
| 58 | 715220 | (13,10,8,6,4,4,3,3,2,2,1,1,1) |
| 59 | 831820 | (12,10,8,7,5,4,4,3,2,2,1,1) |
| 60 | 966467 | (12,9,8,7,6,6,4,3,2,1,1,1) |
| 61 | 1121505 | (12,10,8,7,6,5,4,3,2,2,1,1) |
| 62 | 1300156 | (12,10,8,7,6,6,4,3,2,2,1,1) |
| 63 | 1505499 | (13,10,8,7,6,5,4,3,2,2,1,1,1) |
| 64 | 1741630 | (13,10,8,7,6,6,4,3,2,2,1,1,1) |
