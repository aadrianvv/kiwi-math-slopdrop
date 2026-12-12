> **ID:** `Wave 43.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [MathOverflow 424040](https://mathoverflow.net/q/424040)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/parity-avoiders-fast.cpp`](checks/parity-avoiders-fast.cpp), [`checks/replay-parity-avoiders.py`](checks/replay-parity-avoiders.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Scope & Prior-Work Credit:** Answers MO 424040 (Alexandersson, 2022; OEIS A354208, A355089) with an exact residue-queue recurrence and an O*(φ^n) bound. The same two-queue recurrence (both patterns, any modulus and shift) with an O(poly(n)(9/5)^n) bound is in Z. He, Zenodo [10.5281/zenodo.24981967](https://doi.org/10.5281/zenodo.24981967) (created 8 Dec 2026, 17:10 UTC). Only here: the periodic-subsequence pruning giving O*(φ^n) (O*(ρ_m^n) for modulus m) and the growth bound > 2.1. Terms: Albert (n ≤ 29), Taylor (n ≤ 50, 2022), Alexandersson (A355089 to n = 42).
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.24981967](https://doi.org/10.5281/zenodo.24981967)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Verification campaign (2026-12):** VERIFIED (the recurrence is also in a December 2026 Zenodo note, see Prior work) — [report](../../../review/reports/wave-43-7.md)

---

# A faster exact recursion for parity-alternating 321- and 123-avoiders

**Theorem.** The number of 321-avoiding permutations of [n] that preserve parity can be computed exactly in O*(φ^n) time and space, where φ=(1+√5)/2 and O* suppresses polynomial factors. This answers [Per Alexandersson's 2022 request for a faster recursion](https://mathoverflow.net/questions/424040/321-avoiding-and-parity-alternating-permutations) (A354208). The same algorithm, with one flag changed at even n, counts 123-avoiding parity-alternating permutations for every n.

More generally, for fixed m≥2 and arbitrary residue offset c modulo m, the method counts 321-avoiders with π(i)−i=c mod m in O*(ρ_m^n), where ρ_m is the positive root of ρ_m^m=ρ_m^{m−1}+⋯+1. In particular it works for parity reversal as well as preservation. No claim is made for algebraicity of the ordinary generating function or the exact exponential growth rate of the counted permutations.

**Statement (verification campaign).** For $`m\ge2`$ and $`c\in\mathbb Z/m`$ let $`N_m(n,c)`$ be the number of 321-avoiding $`\pi\in S_n`$ with $`\pi(i)-i\equiv c\pmod m`$ for all $`i`$. The recurrence below computes $`N_m(n,c)`$ exactly, with $`O^*(\rho_m^n)`$ states and transitions (bit operations up to polynomial factors); $`\rho_2=\varphi`$. A354208 is $`N_2(n,0)`$ and the parity-preserving 123-avoiders (A355089) are $`N_2(n,(n+1)\bmod 2)`$. Separately, $`\lim_n N_2(n,0)^{1/n}`$ exists and exceeds $`2.1`$. The source asks "Can one find some more efficient way of generating the above sequence? A generating function, or a recursion?", where the existing method listed all 321-avoiders.

## Two increasing lists

A permutation avoids 321 iff both its strict excedance subsequence and its weak nonexcedance subsequence are increasing. Sufficiency follows because a descending triple contains two elements of the same list. For necessity, if p<q and π(p)>π(q)>q, at least one of the values ≤q is after q by pigeonhole, giving a triple. If π(q)<π(p)≤p, among the p−1 values before p there must be one >π(p), since at most π(p)−2 smaller values are available there.

Let A be the strictly excedant positions, and B their values. The permutation is determined by the order-preserving matching A→B and the order-preserving matching of their complements. A pair of position/value membership words yields such a permutation if the former matching has position < value and the latter has position ≥ value for each matched pair. There is no choice once the two words are fixed.

## Exact recurrence

Scan t=1,…,n simultaneously as position and as value. Record two ordered queues:
- X holds strict-excedance positions already seen but not assigned a value.
- Y holds weak-nonexcedance values already seen but not assigned a position.

The queues contain only residues, not times. In a valid prefix, they have the same length h: after scanning t, h equals (# positions from A) minus (# values from B). Each position or value gets its membership bit, so at each step try all four choices (a,b) indicating whether the next position is in A and the next value is in B.

1. If b=1, pop the oldest X and compare its residue to the current value residue (current value minus old position must be c). It must exist before the current step, enforcing strictness. Then if a=1 append the current position residue to X.
2. If b=0, append the current value residue to Y. If a=0, pop the oldest Y and compare its residue to the current position residue (old value minus current position must be c). It can be the value just appended, as the inequality is weak.

A missing head or mismatch discards the transition. Otherwise add the count from the predecessor state to the resulting state. Start with both queues empty, and read the empty state after n steps. By the increasing-list characterization, each accepted pair of membership words gives one and only one admissible permutation. The full stored histories cannot affect any later match beyond their queue residues, so summing equal states is exact.

At layer t, require additionally that X+c and Y−c, as residue words, are each subsequences of the remaining periodic word at times t+1,…,n. This is necessary because all pending matches have to occur at distinct future indices in order. It is not asserted sufficient, but discarding a state that fails it does not change the result. Greedy earliest embedding tests each condition in O(n) time. For binary residues the minimal needed length is the number of bits plus the number of equal-neighbor transitions, plus one if the first bit does not match the first available residue.

## Improved complexity bound

A periodic list with period m of pairwise distinct letters has O(ρ_m^u) distinct subsequences in a window of length u. Each subsequence's greedy earliest embedding is uniquely specified by successive positive jumps from time zero (first chosen time included), each between 1 and m. Conversely such jumps specify a word. The number of such compositions of total length at most u grows as O(ρ_m^u), by the m-step Fibonacci recurrence. For m=2 this is O(φ^u).

Every stored queue is a subsequence of the prefix periodic word, since pending entries are actual increasing times. Also, up to its fixed residue shift, it is a subsequence of the suffix word by pruning. Thus the number of possible words for each queue is O(ρ_m^{min(t,n−t)}), independent of the starting phase. The number of paired states at a layer is at most O(ρ_m^{2min(t,n−t)})≤O(ρ_m^n). Each creates at most four transitions; queue data and arithmetic have polynomial bit length (counts bounded by 4^n for prefixes). This proves the claimed bit-complexity upper bound with a hash dictionary in expected constant probes per lookup, or deterministically using an ordered map at polynomial overhead.

## Listing really costs more: growth constant strictly exceeds 2.1

The direct sum of two parity-preserving 321-avoiders stays in the class, and every member has a unique factorization into direct-sum-indecomposable members. Indices and values in each block are both shifted by the same amount, so the parity condition survives passing to a block even when the shift is odd. If a_n is the total, b_j the indecomposable count, then a_0=1 and b_j=a_j−Σ_{i<j}b_i a_{j−i}. From the exact verified coefficients through n=36, a rational check gives Σ_{j=1}^{36} b_j (10/21)^j>1. Keeping just these allowed factors gives an ordinary generating function 1/(1−Σ_{j≤36} b_j z^j), whose smallest positive pole is <10/21. Thus even this subclass has limsup growth >2.1. The full class is supermultiplicative under direct sums, so its nth-root growth exists and is >2.1. In particular the 2.0 heuristic mentioned in the source thread is false, and any algorithm explicitly listing each object has strictly higher exponential cost than the proposed recurrence.

## Reversal and scope

Reversing the position order turns 123 avoidance into 321 avoidance. It changes the parity condition by n+1 mod 2. Thus for odd n use c=0, and for even n use c=1. This gives exact counts also for the even orders not covered by the original post's observation.

*(Verification campaign: even-order 123 counts were already computed by enumeration — Albert in the MO thread, and A355089 to $`n=42`$ by Alexandersson, Sep 2026; the recurrence reproduces all of them, see Reproducibility.)*

## Prior work and what is new

*Verification campaign.* (1) Z. He, "A residue-queue count for parity-preserving pattern avoidance", Zenodo [10.5281/zenodo.24981967](https://doi.org/10.5281/zenodo.24981967), created 8 Dec 2026, 17:10 UTC: the same bi-increasing decomposition, the same pair of residue queues with the same four flag transitions, the same reversal with shift $`(n+1)\bmod2`$ for 123, and the same general modulus/shift; its state bound uses only the length pruning $`h\le n-i`$ and gives $`O(\mathrm{poly}(n)(9/5)^n)`$ deterministic bit operations; it also notes that direct sums give growth at least $`171238^{1/20}\approx1.83>9/5`$. Only in this file: the periodic-subsequence pruning and the resulting $`O^*(\varphi^n)`$ and $`O^*(\rho_m^n)`$ bounds, and the growth bound $`>2.1`$ from the indecomposable decomposition through $`n=36`$. (2) Peter J. Taylor computed A354208 to $`n=50`$ in June 2022 (OEIS b-file); $`a(50)\approx5\cdot10^{15}`$ is far beyond listing, so a non-enumerative method existed then; He cites a "bitmask recursion" by Taylor accompanying the thread, which the campaign could not locate (the surviving MO comments describe only a bitmask DFS). (3) The bi-increasing characterization of 321-avoiders is standard (Reifegerste, [arXiv:math/0212247](https://arxiv.org/abs/math/0212247)).

Known ingredients: the two increasing subsequences (the standard bi-increasing description of 321-avoiders), the earliest-embedding bound for alternating words, and the published coefficient data in the thread and [OEIS A354208](https://oeis.org/A354208). The target specifically asks for an efficient recursion, not a closed form. Prior thread methods enumerate individual permutations by DFS, and OEIS lists a table through n=50 but no matching recurrence in its indexed record. A targeted search of the exact source ID, sequence identifier, and description with public GitHub, Left to Solve, Lean and agent-proof registry terms did not locate the same algorithm. Priority remains provisional. The ordered pair of parity queues with suffix pruning is the new counting mechanism.

## Reproducibility

Role: **SANITY-ONLY** (correctness of the recurrence and the complexity bound are proved in the text) except that the growth bound $`>2.1`$ uses the exact coefficients through $`n=36`$, which the script checks against the published values and recomputes (**THEOREM-CRITICAL** for that one claim).

```
cd results/enumerative-combinatorics/wave-43-7-parity-alternating-321-avoiders
python3 checks/replay-parity-avoiders.py            # about 20 s
g++ -O2 -std=c++20 -o /tmp/pf checks/parity-avoiders-fast.cpp
/tmp/pf 50 0     # A354208(50): 5049662543694447, about 30 s
/tmp/pf 42 1     # A355089(42): 7199881546166 (123-avoiders, even n uses flag 1)
```

The Python script asserts the 37 published terms $`n\le36`$ of A354208, brute-force agreement for 321 and 123 with $`n\le9`$, and $`\sum_{j\le36}b_j(10/21)^j>1`$ in exact rationals; it then prints `(count, visited states)` for $`n=30,36,40,44`$, ending with `44 (38030408176110, 6752094)`. The C++ program needs C++20 (`std::bit_width`, `std::popcount`) and 128-bit integers (valid to $`n\le60`$). The campaign checked $`n=50`$ against the OEIS b-file of A354208 and $`n=30,36,40,41,42`$ against the b-file of A355089.
