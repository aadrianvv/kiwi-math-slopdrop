> **ID:** `Wave 50.4` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [Giuliani–Lipták–Masillo (ICTCS 2022)](https://ceur-ws.org/Vol-3284/4242.pdf)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-binary-clustered-conjectures.py`](checks/check-binary-clustered-conjectures.py), [`checks/check-binary-clustered-trimming.py`](checks/check-binary-clustered-trimming.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits ICTCS 2022 for ascending/single-b cases; retained scope is full binary classification and qualitative fixed-k finiteness.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The first three binary nice-position conjectures

**Result.** For fully clustered binary words of length n that use both letters:

1. Exactly n words have one nice position, for n≥2: all ascending two-run words and the descending word with just one b.
2. Exactly one word has two nice positions when n≥3 is odd, namely b^((n+1)/2) a^((n−1)/2). No word has two nice positions when n≥8 is even.
3. For n≥5 the maximum number of nice positions is ceil(n/2), attained only by the two descending words with respectively 2 and n−1 b's.

These answer Conjectures 1–3 of [Giuliani–Lipták–Masillo, ICTCS 2022](https://ceur-ws.org/Vol-3284/4242.pdf) in their substantive ranges as a single result. With the convention used in their count, n=1 has no word using both letters, so the all-n notation in Conjectures 1 and 2 begins at the relevant binary lengths. Conjecture 3's literal every-n claim fails at n=3: only bba has two nice positions. It holds at n=2 and n=4 as well (at n=2 both words have just one nice position). The authors already present short-length data, so tiny-case exceptions are not a separate novelty claim. The companion finiteness note also proves the separately stated qualitative Conjecture 4.

## 1. Two descriptions of the sentinel permutation

A position i in {0,...,n} is nice if inserting a unique least sentinel at i gives a Burrows–Wheeler image, equivalently a single stable-rank cycle. Ascending words have only i=n (the last original index is fixed), and b a^(n−1) has only i=1. These are the paper's Lemma 5 and Proposition 5.

Write w=b^r a^(n−r) with 1≤r<n, set N=n+1, and let S_r be its nice-position set. Its unaugmented rank permutation π on [0,n) is rotation by −r. On [0,N) with a sentinel at i, i maps to zero; j≠i maps to
1 + ((j−1_{j>i}+n−r) mod n).
Write R_r(j)=j−r mod N. The augmented rank permutation is R_r P_(r,i), where P_(r,i) takes i to r, shifts every other point of the integer interval between i and r one step toward i, and fixes the complement. This follows by substitution in the displayed rank formula. P is the forward interval cycle if i>r and the backward interval cycle if i<r.

A second form comes from embedding π shifted by one, and fixing 0, in a permutation G of [0,N). In those coordinates the augmented rank permutation is G(0 1 ... i), since the prefix shifts the original indices before applying G. If d=gcd(n,r), then G has d+1 cycles, and at least d transpositions are needed to join them. At i=d, the prefix cycle takes one point from each cycle (the first d indices on the original rotation represent all classes mod d) and joins them. It follows that min S_r=d, and the sign of G(0 1 ... i) also implies that every nice position has i congruent to d mod 2.

## 2. Reflection and two central witnesses

For 2≤r≤n−1 put r'=N−r, also in [2,n−1]. For 1≤i≤n, invert R_r P_(r,i), use cyclic conjugacy of a product to obtain R_r^-1 P_(r,i)^-1, and conjugate by translation by r'−i mod N. The translation commutes with R_r^-1. It sends the original interval endpoints r,i to N−i,r' respectively; the interval does not wrap under this translation because its endpoints both remain between 1 and n in the same integer order. The new interval cycle is P_(r',N−i). Thus the two permutations have the same cycle type. Zero is never nice (it is fixed), so
S_(N−r) = {N−i : i in S_r}.
In particular max S_r=N−gcd(n,r−1).

Now write D=gcd(N,r). The rotation R_r has D cycles, its residue classes mod D. The two positions i=r−D+1 and i=r+D−1 lie between 1 and n because D divides both r and N−r. In either case the interval with endpoints r,i has D points, one per rotation cycle. Therefore multiplying R_r by either orientation of its interval cycle joins all D cycles. Both these positions are nice, with one common position r if D=1.

More generally if an interval has fewer than D points, some rotation cycle misses it; that cycle survives unchanged in the product and cannot exhaust all N points. If an interval meets all rotation cycles, the number of cycles of R_r P equals the number of cycles of its induced return permutation on the interval, which is the first return of R_r composed with P. Indeed, P acts on the interval only, so one first applies P and then follows R_r until back in the interval. The first return of R_r depends on the interval's length up to translation, not its starting location. This will let us compare two reflected intervals centred on r without assuming that P has the same orientation.

## 3. Exactly one or two nice positions

For 2≤r≤n−1 set d'=gcd(n,r−1). The minimum d and maximum N−d' are distinct, since d≤n−r and d'≤r−1 give d+d'≤n−1. This proves Claim 1.

For n≥7, if d>1 then the source's Proposition 6 gives d+2 in S_r. It differs from N−d' except if d+d'=n−1. In that equality case a=n−r and b=r−1 satisfy a divides b+1 and b divides a+1. If equal, both are 1. Otherwise, interchanging if necessary, b=a+1, so a divides 2. The resulting n is at most 6. Thus there are at least three nice positions when d>1 and n≥7; by reflection the same holds when d'>1. One of d,d' is even if n is even, giving the even statement.

It remains to consider d=d'=1 for odd n, where {1,n} is already nice. For D=1, r itself is a third position. For D>1, the distinct central witnesses r−D+1,r+D−1 both lie in {1,n} only if r=D and N=2r. In that case the source's Proposition 7 already proves that there are precisely two. At n=3 and n=5 direct stable-rank computation (see checker) gives the same odd statement. This proves Claim 2.

## 4. Exactly which words maximize the number of nice positions

The sign condition implies |S_r|≤ceil(n/2), and the source already verifies attainment by r=2 and r=n−1. The ascending words and r=1 are not maximal for n≥5. To rule out all other r, it suffices to find a missing position of the required parity, in the following cases.

**Even n.** By reflection choose r even. The candidates are then even, and if all are nice we must have min S_r=2. Here r≠2,n−1 means 4≤r≤n−2. As N is odd, either D≥3 or D=1. If D≥3, position r is not nice (its interval has only one point). For D=1 consider i=r±2. The two intervals have length 3, so their R_r first returns are the same oriented 3-cycle under translation. The P cycles have opposite orientations. One is the inverse of the first return and its product is the identity, not a 3-cycle. Thus at least one of the eligible positions is missing.

**Odd n.** To reach ceil(n/2) all odd positions must be nice, since there are fewer even positions. If D=1 then r is odd; for nonextremal r, both r±2 lie in [1,n]. The same length-3 argument excludes one. If D≥3 and r is odd then r is missing. If D≥3 and r is even then D≥4 and r±1 are missing, as an interval of size 2 cannot meet all D cycles.

There remains D=2 with r even. The two intervals for i=r±5 have length 6. If both fit, their R_r first returns are identical up to translation and equal to +2 or −2 modulo 6: the two classes mod 2 each meet three consecutive elements in the scaled rotation on N/2 points, with identical orientation. The P cycles are +1 and −1 modulo 6. One product is ±3 modulo 6 and not a 6-cycle. If one of the intervals does not fit, r is 4 or its reflected value N−4, apart from the two extremizers. Reflect to r=4. Then N/2 is odd and the scaled rotation is −2, with encounter times 0,(N/2−1)/2,N/2−1 for the sites 0,1,2 starting at 0. The return is +2 modulo 6; the interval i=r+5 has P=+1 and gives the noncyclic product +3. This interval fits whenever n≥9; for n=5, r=4 is an extremizer, and for n=7, r=4 has D=4, already handled. This proves Claim 3.

## Replay and novelty

checks/check-binary-clustered-conjectures.py uses the inverse stable permutation of each explicitly sorted sentinel word for 173,800 position comparisons through length 80. The general proofs do not depend on these tests except for the directly reproducible n=3 and n=5 boundary evaluations in Claim 2. Earlier results credited above are the individual extreme families, first nice position, and two witnesses when gcd>1; the reflection, central witnesses and forced missing interior positions are the steps that close the conjectures. Giuliani's later thesis §5.6.2 restates all three conjectures. No matching solution located in the original article, thesis, exact-title/phrase literature searches, prior wave archive or the LeftToSolve public PR search. Conjectures 1–3 get one published-source slot; the ternary classification studied in 50.02 does not answer any of them.
