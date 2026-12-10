> **ID:** `Wave 43.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [MathOverflow 424040](https://mathoverflow.net/q/424040)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/parity-avoiders-fast.cpp`](checks/parity-avoiders-fast.cpp), [`checks/replay-parity-avoiders.py`](checks/replay-parity-avoiders.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A faster exact recursion for parity-alternating 321- and 123-avoiders

**Theorem.** The number of 321-avoiding permutations of [n] that preserve parity can be computed exactly in O*(φ^n) time and space, where φ=(1+√5)/2 and O* suppresses polynomial factors. This answers [Per Alexandersson's 2022 request for a faster recursion](https://mathoverflow.net/questions/424040/321-avoiding-and-parity-alternating-permutations) (A354208). The same algorithm, with one flag changed at even n, counts 123-avoiding parity-alternating permutations for every n.

More generally, for fixed m≥2 and arbitrary residue offset c modulo m, the method counts 321-avoiders with π(i)−i=c mod m in O*(ρ_m^n), where ρ_m is the positive root of ρ_m^m=ρ_m^{m−1}+⋯+1. In particular it works for parity reversal as well as preservation. No claim is made for algebraicity of the ordinary generating function or the exact exponential growth rate of the counted permutations.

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

Known ingredients: the two increasing subsequences (the standard bi-increasing description of 321-avoiders), the earliest-embedding bound for alternating words, and the published coefficient data in the thread and [OEIS A354208](https://oeis.org/A354208). The target specifically asks for an efficient recursion, not a closed form. Prior thread methods enumerate individual permutations by DFS, and OEIS lists a table through n=50 but no matching recurrence in its indexed record. A targeted search of the exact source ID, sequence identifier, and description with public GitHub, Left to Solve, Lean and agent-proof registry terms did not locate the same algorithm. Priority remains provisional. The ordered pair of parity queues with suffix pruning is the new counting mechanism.

Replay with `python checks/replay-parity-avoiders.py`; a compact C++ implementation is also included for larger orders.
