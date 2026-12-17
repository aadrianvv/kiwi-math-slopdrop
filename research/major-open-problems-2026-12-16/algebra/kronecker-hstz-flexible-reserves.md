# Flexible reservations for the signed band transfer

This is a sufficient-condition refinement of §4 of the [large-index proof](kronecker-refined-hstz-large-explicit.md), not a whole-degree closure by itself.

Write \(k=m-2\ge8\), \(N=N_k=k(k+1)/2\), \(K=2m-1\), and let \(h=(h_1,h_2,\ldots,h_w)\) be the column heights of the output under test. Choose reserve heights \(0\le e_i\le h_i\), and let \(a\) be the decreasing rearrangement of \(h-e\). Suppose
\[
 1\le d\le4,\qquad 0\le q\le8,\qquad dq+7+d\le K,\qquad
 \sum_i\min(d,a_i)\ge K,\qquad
 \sum_{i\le q}\max\big(0,\lfloor(a_i-d)/2\rfloor\big)\ge r.          \tag{1}
\]
To turn ordinary band support into both signs it suffices to have the two guarantees:

1. Either \(N>2w\), or at least one reserve column has height at least three.
2. Either at least two reserve columns each have height at least two, or \(h_1<N-k+1\).

Indeed the complement construction in [OpenAI, §4.5](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/main.pdf#page=14) works with the reduced profile \(a\) regardless of its total size: (1) supplies a complement of exactly \(K+2r\) cells, embedded in those capacities. Carry its column charges back to the original columns, and take as triangle type the sorted-column residual \(\mu\) of size \(N\). It contains all designated reserves. Its height is at least three either by a reserve or because its width is at most \(w\) and \(N>2w\). It cannot be the sign label or the possible critical hook \((k,1^{N-k})\), since both are hooks and are ruled out by the two reserve columns, or have first-column height at least \(N-k+1\) and are ruled out by \(h_1\). The signed cyclic staircase theorem therefore supplies both signs on the triangle. The common marked-alphabet projection is flip-equivariant, so either ordinary sign of the complement yields both signs in the target by columnwise LR and the triangle quotient.

In particular, when \(N>2w\) only a **2+2 reserve** in any two distinct columns of height at least two is needed. It need not use the first two columns: later columns may cost nothing in the path capacity if their retained heights are still at least \(d\), and nothing in the extra capacity if the leading \(q\) reduced columns are unaffected. If both \(N>2w\) and \(h_1<N-k+1\), no reserve is necessary.

## Exact fixtures

For the parity-compatible \(m=10,r=17,n=89\), the older first-two 3+2 reserve fails the direct band test on the following genuine post-band profiles:
* \(h=(31,10,8,8,8,8,8,8)\). The new first-two 2+2 reserve gives \(a=(29,8^7)\). With \(d=3,q=3\), the path capacity is 24 and the extra capacity is \(13+2+2=17\).
* \(h=(34,12,11,11,11,10)\). The new reserve gives \(a=(32,11^3,10,10)\). With \(d=4,q=2\), the path capacity is 24 and the extra capacity is \(14+3=17\).

In both cases \(K=19\) and \(N_8=36>2w\). Thus the flexible-reserve transfer certifies both flip signs on these two exact outputs, without altering the source or adding a new packet. This does not certify all other outputs at degree 89.

