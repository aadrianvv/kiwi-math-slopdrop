> **ID:** `Wave 50.1` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [MathOverflow 509248](https://mathoverflow.net/q/509248)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-non-squashing-dyadic.py`](checks/check-non-squashing-dyadic.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Epstein Thm. 7.3 (implies power-of-two identity) and Sloane–Sellers/OEIS A089177; retained scope is the dyadic-block formula proof.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-50-1.md)

---

# The dyadic block formula and the A078121 row identity

**Source and scope.** [MO509248](https://mathoverflow.net/questions/509248/row-polynomials-of-number-of-non-squashing-partitions-of-n-into-k-parts) asks for proofs of two polynomial identities. Both are proved below for their entire domains. This is one proof request, not two open-problem solves. The power-of-two identity is independently derivable from published prior; see the scope note below.

Set R_0=1 and R_n=R_{n-1}+xR_{floor(n/2)} for n≥1; define T(n,k)=[x^k]R_n. Write L(n)=floor(log_2 n) for n≥1 and L(0)=-1. By induction the recurrence has deg R_n=L(n)+1 and leading coefficient 1 at powers of two. In fact for the degree claim, the second term has precisely that degree, with a positive coefficient and no cancellation. For the leading coefficient at powers of two, R_{2^L-1} has one less degree, so induction gives 1. Put Q_n=x^{L(n)+1}R_n(1/x), including Q_0=1.

## 1. The block identity

For 0≤m<2^L,

```math
R_{2^L+m}(x)=\sum_{k\ge0}T(m,k)x^k R_{2^{L-k}}(x).
```

Here only k≤L can occur. Prove this by block induction on L and within the block by induction on m. The case m=0 includes the entire L=0 block. For m≥1 the consecutive difference of the right-hand sides, at m and m-1, is

```math
x\sum_{j\ge0} T(\lfloor m/2\rfloor,j)x^j R_{2^{L-1-j}}(x)
=x R_{2^{L-1}+\lfloor m/2\rfloor}(x).
```

The first equality uses the defining recurrence for T, and the second uses the previous block since floor(m/2)<2^{L-1}. This is exactly the consecutive difference on the left. Reverse the identity at degree L+1 to obtain

```math
Q_{2^L+m}(x)=\sum_{k=0}^{L(m)+1} T(m,k) Q_{2^{L-k}}(x),
```

the second conjectured identity. The same proof, replacing 2 by an integer radix b≥2 and R_{floor(n/2)} by R_{floor(n/b)}, gives the unreversed identity on every interval [d b^L,(d+1)b^L), 1≤d<b, with anchors R_{d b^{L-k}}. Its reversal at degree L+1 holds there too.

## 2. A self-contained proof for the dyadic anchor

Write B_0=1 and B_j=Q_{2^{j-1}} for j≥1, and b_{j,i}=[x^i]B_j. At a block boundary,

```math
B_{j+1}=B_j+xQ_{2^j-1}\qquad(j\ge1)
```

by reversing the defining recurrence at n=2^j. For j≥1, apply the block formula to 2^j-1=2^{j-1}+(2^{j-1}-1). Combined with the preceding boundary formula applied to B_j, this gives

```math
B_{j+1}-B_j=x\sum_{i=1}^{j}(b_{j,i}-b_{j-1,i})B_i.
```

For j=1, use B_1−B_0=x=xQ_0, so no negative exponent occurs. To check the indexing, $`[x^i] (B_j-B_{j-1})=T(2^{j-1}-1,j-i)`$, whose block anchor is B_i. Also b_{j,0}=1 for all j. Sum these difference identities, starting at B_1=1+x, to obtain

```math
B_{j+1}=1+x\sum_{i=0}^j b_{j,i}B_i .
```

Thus b_{j+1,k}=\sum_i b_{j,i}b_{i,k-1} for k≥1 and b_{j+1,0}=1. This is exactly the defining A078121 recurrence; induction yields b_{j,i}=M(j,i), proving the first conjectured identity Q_{2^n}=\sum_k M(n+1,k)x^k for every n≥0.

The block formula also gives a digit recursion: maintain R_m from the lower set bits and multiply its coefficient vector by the triangular anchor block when the next set bit is added. With all anchor rows precomputed by the displayed recurrence, a dense implementation takes O((log n)^3) integer operations, not a polynomial-in-n scan. This is an arithmetic count, not a bit complexity claim. The question's own program already implements a related digit recursion; no separate novelty credit.

## 3. Prior-work boundary and correctness checks

- [Sloane–Sellers](https://arxiv.org/abs/math/0312418) (Discrete Math. 294 (2005)), Theorem 5 and eqs. (25)–(27), give the recurrence and the column generating functions for non-squashing partitions by number of parts; the triangle of [OEIS A089177](https://oeis.org/A089177) is their $`a(2n,k+1)`$ for $`n\ge1`$ (checked numerically for $`n\le40`$). [A078121](https://oeis.org/A078121) documents the matrix recurrence and lists the coefficient formula for $`M(n,k)`$ as a conjecture.
- [Epstein, Theorem 7.3](https://github.com/Eppie/oeis-proofs/blob/feafd9b033ee5f4391b001d3dfd4d706b6ddf0ba/proofs/A000123.md#7-the-a078121-closed-form-kurkovs-conjecture) already gives a coefficient formula for M(N,j) which implies the first question. The recurrence-defined T(n,k) counts non-squashing k-part lists of total **at most** n, not exactly n (T(n,1)=n). Indeed, for positive k the number of lists of total exactly n is the cumulative (k−1)-part count through floor(n/2), by removing the last part and adding it back as the complement to n. A non-squashing list has nonnegative slack variables a_1−1 and a_i−sum_{h<i}a_h for i>1, giving weights 2^{k-1},...,1. Thus T(2^L,k) counts nonnegative multiplicities of weights 1,2,...,2^{k-1} with sum at most 2^L−2^{k-1}. At N=L+1,j=L+1−k, Epstein's coefficient counts exact partitions of 2^{L+1}−2^k into weights 1,2,...,2^k. Double the slack-vector weights and fill the remaining even deficit with unit parts to see the equality. The endpoints k=0 and the smallest dyadic block agree directly. Thus the anchor is not claimed new as an identity. Section 2 is an independent short proof.
- [Bowles's parity recurrence proof](https://sulayman-bowles.dev/research/mathematics/two-requested-recurrence-proofs) and [Epstein's closed diagonal proof](https://github.com/Eppie/oeis-proofs/blob/feafd9b033ee5f4391b001d3dfd4d706b6ddf0ba/proofs/A078121-diagonal.md) answer distinct questions; reverse-polynomial comparison gives no second credit for those. Exact title/ID, related OEIS sources, public proof repository and internal archive screens did not locate the full lower-bit convolution proof. Novelty is limited to that proof unless an earlier equivalent is located at closeout.
- Replay (standard Python): python3 checks/check-non-squashing-dyadic.py.

## Prior work and what is new

Known: the recurrence and column generating functions (Sloane–Sellers 2005, Theorem 5, eqs. (25)–(27)); the coefficient formula for $`M(n,k)`$ (conjectured in OEIS A078121, proved as Epstein's Theorem 7.3, in a public repository page that postdates 22 July 2026); together with the slack-variable comparison above these give the first (power-of-two) identity. What this note adds: a proof of the second identity (the block expansion over the binary remainder, for every $`n`$), its radix-$`b`$ analogue, and a short self-contained proof of the power-of-two identity from it. No earlier proof of the block identity was found in the review's searches. A later record, Zenodo 25117758 (created 2026-12-12 09:04 UTC, after this collection's public release), proves the same block identity by the same first-difference argument and derives the first identity from Sloane–Sellers and the A078121 coefficient proof.
