> **ID:** `Wave 10.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2021
> **Target / Source:** [Yap–Wehlau–Zaguia, Electron. J. Combin. 28(3), P3.18, §8](https://arxiv.org/abs/2101.12061)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_signed_displacement.py`](checks/replay_signed_displacement.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Answers the two requests of Yap–Wehlau–Zaguia (EJC 28(3) (2021) #P3.18, §8): a finite transfer matrix (rational generating function) for S_(k,n) for each fixed k, and no k >= 3 has |S_(k,n)| = |Av_n(R_ℓ)| for all n. The case k = 2, ℓ = 4 is Gao–Kitaev's observation (EJC 26(3) (2019) #P3.26; OEIS A214663) with Yap–Wehlau–Zaguia's bijection; k = 0, 1 match R_2, R_3 trivially.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-10-7.md)

---

# A fixed transfer for bounded signed displacement, and no higher R-match

Draft answer to the two linked requests in [Yap–Wehlau–Zaguia (2021), §8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i3p18/pdf/#page=40). For a permutation π of [n], set D_i=Σ_{j≤i}(π_j−j). For every fixed k≥3 enumerate S_(k,n)={π : D_i≤k for every i}; and ask whether for some such k and some length ℓ the counts equal |Av_n(R_ℓ)| for every n. The published k=2, ℓ=4 equality is prior; the all-k algorithms for rational POPs do not enumerate these bounded prefix sums or establish nonequality. Targeted searches found the earlier k=2 sequence, not a matching higher bound result.

**Theorem.** For every k≥0 the fixed finite matrix below enumerates S_(k,n) exactly. For every k≥3 and every ℓ≥2 the two sequences S_(k,n) and Av_n(R_ℓ) differ.

## 1. No higher match: the first deficit is too small

For a prefix of length i, the smallest sum is from [i], so D_i≥0, and the largest D_i is i(n−i). The first length where a permutation violates k is therefore n0=min{n : floor(n²/4)>k}; n0≥4 for k≥3. Conversely R_ℓ does not exclude anything before length ℓ, and forbids exactly half the permutations at length ℓ (those whose first entry exceeds the last). Thus equality of sequences requires ℓ=n0 and exactly half the permutations forbidden at n=n0. We show strictly fewer are forbidden.

Let cπ be the value complement, i.e. (cπ)_j=n+1−π_j. Its prefix excess equals i(n−i)−D_i. Suppose both π and cπ violate k. Let i and j give their respective violations. Then

```math
2(k+1)\le D_i-D_j+j(n-j).
```

If i≤j, the least possible sum of the j−i entries between the two prefixes is 1+...+(j−i), hence D_i−D_j≤i(j−i). If i≥j, their greatest possible sum is the sum of the largest i−j values, hence D_i−D_j≤(i−j)(n−i). In either case the right side is at most ab+bc+ca with a,b,c the lengths of the three blocks cut at i,j; in particular it is at most n²/3. But minimality of n gives k≥floor((n−1)²/4). Consequently

```math
2(k+1)\ge (n-1)^2/2+3/2 > n^2/3,
```

the strict inequality following from n²−6n+12>0. Contradiction. Value complementation sends every forbidden permutation to a distinct allowed one.

Moreover there is an allowed complementary pair. Use the permutation 1,n,2,n−1,3,n−2,..., stopping once each value has been written once, and its complement. At even i both prefix excesses are i(n−i)/2. At odd i the larger prefix excess is (i+1)(n−i)/2. At all cuts the excesses are at most floor((n+1)^2/8). For n≥6 this is at most floor((n−1)^2/4); at n=5 it is 4, and at n=4 it is 3≤k. Hence both permutations are allowed. There are strictly more than n!/2 allowed permutations, refuting the only possible first-deficit length for an equality.

## 2. Exact fixed matrix for S_(k,n)

At a cut after i choices let A_i be the set of chosen positive values. Regard all nonpositive integers as chosen throughout. Set

```math
U_i=\{h\le 0:i+h\notin A_i\cup\mathbb Z_{\le0}\},\qquad
V_i=\{h>0:i+h\in A_i\}.
```

Always |U_i|=|V_i|, and

```math
D_i=\sum_{h\in V_i}h-\sum_{h\in U_i}h.
```

Thus if D_i≤k, then U_i⊆{1−k,...,0} and V_i⊆{1,...,k}. The lower cutoff uses the fact that nonempty U forces nonempty V and the latter contributes at least one. Also π_(i+1)−(i+1)=D_(i+1)−D_i, so every allowed next value has offset h=π_(i+1)−i in {1−k,...,1+k}.

Use as state universe the finite pairs (U,V) in these ranges of equal size and excess at most k, including the empty pair. Its chosen offsets relative to the old cut are exactly

```math
C=(\mathbb Z_{\le0}\setminus U)\cup V.
```

For each h∈{1−k,...,1+k} outside C, insert h into C and subtract one from all offsets, corresponding to moving the cut. The new state is the missing nonpositive and present positive offsets of that shifted set; discard the transition unless the new state is in the universe. This rule on infinite half-lines uses just finite differences. Let M_k count the choices connecting each pair of states. With e the all-empty coordinate vector,

```math
|S_{k,n}|=e^\top M_k^n e,\qquad
\sum_{n\ge0}|S_{k,n}|x^n=e^\top(I-xM_k)^{-1}e.
```

For k=0 the same definitions give a single self-loop. For all k the starting state specifies exactly the nonpositive chosen integers. Transitions add one unused positive value, and final emptiness states exactly that the first n positive values, and no others, were chosen. The tracked excess is the stated prefix sum at every step. Conversely every permitted permutation supplies the unique transition history with those choices. This proves the formula.

## Prior work and what is new (verification campaign, 2026-12)

The questions are in Yap–Wehlau–Zaguia, *Permutations avoiding certain partially-ordered patterns*, Electron. J. Combin. 28(3) (2021) #P3.18 ([arXiv 2101.12061](https://arxiv.org/abs/2101.12061)), §8 ("It could also be interesting to enumerate $`S_{k,n}`$ … for all $`k\ge3`$, and check if there exist any $`k`$ and $`\ell`$ such that $`|S_{k,n}|=|\mathrm{Av}_n(R_\ell)|`$ for all $`n\ge1`$"); $`R_\ell`$ is the POP of size $`\ell`$ with the single relation "first > last" (their Definition 5.1). The equality for $`k=2`$, $`\ell=4`$ was observed by Gao and Kitaev (Electron. J. Combin. 26(3) (2019) #P3.26) and is OEIS [A214663](https://oeis.org/A214663) (generating function $`1/(1-x-x^2-3x^3-x^4)`$); Yap–Wehlau–Zaguia give a bijection. For $`k=0`$ and $`k=1`$ the sequences are $`1`$ and the Fibonacci numbers, equal to $`|\mathrm{Av}_n(R_2)|`$ and $`|\mathrm{Av}_n(R_3)|`$, so the answer to the second request is exactly: matches occur for $`k\le2`$ (with $`\ell=k+2`$) and for no $`k\ge3`$. Reviewer's remark: a state $`(U,V)`$ is the Frobenius-type (Maya diagram) description of the partition of size $`D_i`$ attached to the prefix set $`A_i`$, so the reachable states are the partitions of size at most $`k`$ (checked: 1, 2, 4, 7, 12, 19, 30, 45 states for $`k=0,\dots,7`$). Transfer matrices of this kind are standard; what this file adds is their use for $`S_{k,n}`$ at every $`k`$ and the complement argument that rules out every match for $`k\ge3`$. The sequences for $`k=3,4,5`$ (1, 2, 6, 20, 48, 121, 313, …; 1, 2, 6, 24, 84, 236, 673, …; 1, 2, 6, 24, 100, 364, 1140, …) are not in the OEIS, and no earlier treatment of either request was found (negative search result; queries in the review report).

## Reproducibility

`python3 checks/replay_signed_displacement.py` (standard library; about 0.1 s) builds the transfer for $`k=0,\dots,9`$, checks it against brute-force prefix-sum maxima for $`n\le8`$, checks the $`k=2`$ values against A214663, and checks $`n!/2<|S_{k,n}|<n!`$ at the first deficit length for the $`k\ge3`$ cases with $`n\le8`$. Expected first line: `All n=0..8: transfer agrees with brute displacement counts at k=0..9`. The script's last two checks (compositions of ones, twos and threes, and linear-extension counts of four-element posets) concern other §8 questions and are not used here. Computation role: SANITY-ONLY (both parts of the theorem are proved in the text).
