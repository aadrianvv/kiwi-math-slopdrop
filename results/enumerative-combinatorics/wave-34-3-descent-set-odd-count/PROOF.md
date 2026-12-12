> **ID:** `Wave 34.3` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [MathOverflow 419698](https://mathoverflow.net/q/419698)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** Question: R. Stanley, MO 419698 (5 Apr 2022). Credits the binary-digit and chain-parity reduction (Chebikin–Ehrenborg–Pylyavskyy–Readdy 2009, §2; Ehrenborg–Fox 2014, Thm 3.2), Tikhomirov’s Apr 2022 MO comment (exact f(63) and the six-ones ratio), Taylor’s MO comments and PR #88642 (n <= 6); retained scope is the arbitrary-n two-rank GF(2) formula. Two Zenodo records of 10 Dec 2026 by Z. He (25029547: f(63) by middle-rank cancellation; 25030319: an all-n half-cube Walsh formula) are parallel work.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.25029547](https://doi.org/10.5281/zenodo.25029547)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-34-3.md)

---

# An exact two-rank formula for the number of odd descent-set counts

**Target.** [Stanley, MathOverflow 419698](https://mathoverflow.net/questions/419698/number-of-sets-s-for-which-number-of-permutations-in-s-n-with-descent-set-s)
asks for a formula or recurrence for the number f(n) of descent sets S
whose exact descent-class cardinality is odd. The Boolean rank
(popcount) reduction and the values for at most five binary ones are
prior: [Chebikin–Ehrenborg–Pylyavskyy–Readdy, §2](https://arxiv.org/abs/0705.2451).
A [Left to Solve formalization report](https://lefttosolve.com/p/mo-419698)
records only six small n-values and explicitly identifies this mismatch
with the arbitrary-n question. Our result is an all-n rank formula,
removing two entire middle layers from the exponential summation, and
a recomputation of f(63)=2,290,502,554,263,486,464, a value already given
by Mikhail Tikhomirov in a comment on the question (6 April 2022) as
2^36·11·1031·2939. *(Verification campaign: the question was asked by
Richard Stanley, not Amdeberhan; the f(63) value is not new.)*
Novelty is a bounded search judgment, not a prioritized publication claim.

## 1. Parity and the Boolean lattice (prior reduction)

Write h for the number of ones in the binary expansion of n.
Let B be the Boolean lattice on an h-set with its bottom and top
removed, and m=|B|=2^h−2. Call a descent position essential if it is
a nonempty proper sum of the binary place values present in n.
The parity of the number of permutations whose descent set is contained
in T equals the parity of the multinomial for the composition with
breakpoints T. That multinomial is odd exactly when the binary addition
of the parts has no carries (Lucas's theorem or the factorial
valuation formula). In this case the binary supports of the cumulative
sums are successive proper subsets of the h present places, forming
a chain in B. Conversely every such chain supplies a no-carry
composition. Inclusion–exclusion for exact descent sets, modulo 2,
therefore says: for D⊆B corresponding to the essential positions
in S, the exact descent-class cardinality has the parity of the number
of chains in D, including the empty chain. Nonessential positions have
no effect on the parity. Thus f(n) is 2^{n−1−m} times the number of
subsets of B with odd chain count.

## 2. Formula eliminating two full ranks

For h≥3 choose any consecutive pair of proper ranks r,r+1, with
u=binom(h,r) and v=binom(h,r+1) elements. Write X,Y for those levels.
For each subset D of the other levels, put

```math
L_D(S)=1+\sum_{W\in D:W\subsetneq S}L_D(W),\qquad
R_D(S)=1+\sum_{W\in D:S\subsetneq W}R_D(W)
\quad\text{in }\mathbb F_2.
```

Compute the first in ascending size and the second in descending size.
They count, modulo 2, chains strictly below or strictly above S in
D, each including the empty chain. Set

```math
c=1+\sum_{W\in D}L_D(W),\quad
a_S=L_D(S)R_D(S)\ (S\in X),\quad
b_T=L_D(T)R_D(T)\ (T\in Y).
```

Finally let M be the u×v matrix with

```math
M_{S,T}=\mathbf1_{S\subset T}L_D(S)R_D(T).
```

Every chain contains at most one element of each of X,Y. A chain
containing both S⊂T cannot have an element strictly between them,
because ranks r and r+1 are consecutive. Thus if x,y are the
membership vectors on X,Y, respectively, its total chain-parity
polynomial is

```math
Q_D(x,y)=c+a^\top x+b^\top y+x^\top M y.
```

This covers disjointly the cases neither level, only one of the
two levels, or both.

Define E(D)=0 unless the two linear systems My=a and M^T w=b
are both consistent over F_2. If they are, choose any solution y0 of
My=a and put

```math
E(D)=(-1)^{c+b^\top y_0}\,2^{u+v-\mathrm{rank}(M)}.
```

The sign is independent of the solution because b is in the row
space of M. Indeed summing (-1)^{Q_D(x,y)} over x gives zero unless
My=a, and otherwise gives 2^u (-1)^{c+b^Ty}. Summing the latter sign
over the affine solution space in y gives zero unless
b annihilates ker M, precisely M^T w=b being consistent. This proves
E(D) is the signed count over all choices in the two levels.

Consequently the answer for arbitrary n with h≥3 is

```math
f(n)=2^{n-1-m}\,\frac{2^m-\sum_{D\subseteq B\setminus(X\cup Y)}E(D)}2.
```

The small cases are f(n)=2^{n−1} for h=1, and f(n)=2^{n−2} for h=2
(two incomparable proper sets, so the parity polynomial is
1+x_1+x_2). Taking r=floor(h/2) is admissible for h≥3 and makes the
formula use 2^{m-u-v} polynomial-size GF(2) eliminations. Unlike
direct enumeration through the parity reduction, it does not sum
over either of the two removed levels.

## 3. Exact evaluation at six binary ones

For h=6 take r=3, so u=20,v=15 and fix subsets at ranks 1,2,5.
Rank 5 is indexed by the unique missing element. The two fixed sets
of flags from ranks 1 and 5 give four types of elements (in neither,
in rank-1 flag, in rank-5 flag, in both). Their multiplicities
a,b,c,d sum to 6. Relabeling the ground set preserves every chain,
so only the 84 quadruples need evaluation, weighted by the
multinomial 6!/(a!b!c!d!). For each, the 15 rank-2 flags range
independently. The resulting signed sum is 30,680,909,900,414,976,
giving (2^62−30,680,909,900,414,976)/2 =
2,290,502,554,263,486,464. For any n with six binary ones the same
integer is multiplied by 2^{n−63}. The C++ replay uses binary Gaussian
elimination; the alternate version eliminates the transposed system
first.

> **Verification campaign note.** The C++ replay described here is not
> bundled in this repository. The value agrees with Tikhomirov's 2022
> value; the bundled script `checks/check_odd_descent_counts.py` checks
> the formula of Section 2 for h ≤ 5 (see Reproducibility) but does not
> redo the h = 6 evaluation.

## Prior work and what is new (verification campaign, 2026-12)

The question is Richard Stanley's (MathOverflow 419698, 5 April 2022). The reduction of Section 1 is Chebikin–Ehrenborg–Pylyavskyy–Readdy, *Cyclotomic factors of the descent set polynomial*, J. Combin. Theory Ser. A 116 (2009) 247–264 ([arXiv 0705.2451](https://arxiv.org/abs/0705.2451)), Theorem 2.1 and Lemmas 2.6–2.8, with the proportions for at most five binary ones in their Table 1; the parity of $`\beta_n(S)`$ as a reduced Euler characteristic of an induced subcomplex of the Boolean order complex is Ehrenborg–Fox, *The descent set polynomial revisited* ([arXiv 1408.6858](https://arxiv.org/abs/1408.6858)), Theorem 3.2, and their concluding remarks ask for the six-ones case. In the comments on the question, Tikhomirov gave $`f(63)=2^{36}\cdot11\cdot1031\cdot2939`$ (6 April 2022) and Taylor described the chain/sublattice reformulation and size data (6 and 11 April 2022). Two Zenodo records by Z. He, both created on 10 December 2026 shortly before this collection's public release, overlap with this file: [10.5281/zenodo.25029547](https://doi.org/10.5281/zenodo.25029547) (02:11 UTC) computes $`f(63)`$ by summing out the middle rank of the six-element Boolean lattice and then an affine phase over the next rank, the same mechanism as Sections 2–3 here specialised to h = 6; [10.5281/zenodo.25030319](https://doi.org/10.5281/zenodo.25030319) (03:13 UTC) gives a different exact formula for every n, with the subset-size refinement, via one Walsh transform on a half cube of size $`2^{N}`$, $`N=2^{h-1}-1`$. What only this file has: the general two-consecutive-rank GF(2) formula, which for every h ≥ 3 sums over $`2^{m-u-v}`$ subsets of the remaining ranks. What only the records have: the size refinement and the half-cube Walsh formula (25030319), and the explicit orbit tables for h = 6 (25029547).

## Reproducibility

`python3 checks/check_odd_descent_counts.py` (standard library; about 1.3 s) recomputes $`f(n)`$ for n ≤ 15 from exact descent-class counts (matching the values in the question), checks the chain-parity reduction for n ≤ 15, checks the two-rank formula against brute force for h = 3, 4 (all admissible r) and for h = 5 against $`f(31)=2^{17}\cdot13\cdot307`$, and checks the arithmetic identity between the f(63) of Section 3 and Tikhomirov's value. It does not redo the h = 6 evaluation. Computation role: SANITY-ONLY for the formula (proved in Section 2); the f(63) value rests on the unbundled C++ computation and on its agreement with two independent computations (Tikhomirov 2022; He, Zenodo 25029547).
