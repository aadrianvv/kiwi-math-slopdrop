> **ID:** `Wave 55.8` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2013
> **Target / Source:** [Bacher–Bernini–Ferrari–Gunby–Pinzani–West (2014), Discrete Math. 321 (DOI:10.1016/j.disc.2013.12.011)](https://doi.org/10.1016/j.disc.2013.12.011)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/dyck-multi-avoidance.py`](checks/dyck-multi-avoidance.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Cites the six-author journal article Bacher–Bernini–Ferrari–Gunby–Pinzani–West (Discrete Math. 2014, DOI:10.1016/j.disc.2013.12.011; distinct from four-author preprint arXiv:1303.3785). Retained scope: simultaneous avoidance (single-pattern theorem is prior; an algorithm producing generating functions for arbitrary pattern sets, for Motzkin and hence Dyck paths, is Bean–Bernini–Cervetti–Ferrari, arXiv:2108.03037). New: the explicit form $`\sum x^r/(1-x)^f`$ and eventual polynomiality for every set.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-55-8.md)

---

# 55.08 · Exact enumeration for arbitrary simultaneous Dyck subsequence avoidance

**Source:** Bacher, Bernini, Ferrari, Gunby, Pinzani and West, [*The Dyck pattern poset*, concluding open problems](https://hal.science/hal-00989619), Discrete Mathematics 321 (2014), 12–23. They ask for the enumeration of Dyck paths avoiding two or more patterns. A pattern here is a **not necessarily consecutive** subsequence of U and D steps. The published paper gives exact and asymptotic results for one pattern; that case is not claimed as new. (The campaign could not open the journal version's open-problem section; the four-author arXiv preprint 1303.3785v1 does not contain this question.)

**Theorem.** For any nonempty finite set $`\mathcal P`$ of nonempty prescribed patterns, the ordinary generating function by Dyck semilength is an explicitly computable finite sum

```math
\sum_{\omega}\frac{x^{r(\omega)}}{(1-x)^{f(\omega)}},
\qquad 0\le f(\omega)\le r(\omega).
```

The summands are specified below by an automaton skeleton and a weak order on a bounded number of step-count variables. In particular the enumeration is **eventually a polynomial, not just a quasipolynomial**, and the formula gives exact finite values, degree, and leading coefficient for every pattern set. It works even for arbitrary nonempty binary patterns, not necessarily Dyck. An empty forbidden pattern makes the answer zero; an empty set of patterns gives the ordinary Catalan sequence and is excluded from the rational assertion.

## Skeletons with one possible loop at each state

For each $`P\in\mathcal P`$, greedily track the length of the longest initial subsequence of $`P`$ already found. Its progress advances by one when the next input letter matches the next required letter, and stays unchanged otherwise. A state is safe if all patterns are still incomplete. Retain the componentwise progress tuple and discard transitions completing any pattern. A transition that changes the tuple strictly increases the sum of its entries, so the strict-transition graph is acyclic. At every safe state at least one of U,D cannot be a self-loop: the next required letter in any chosen pattern advances that component or leaves the safe states altogether.

Record the finite sequence of strict transitions of an avoiding word, with their input labels. At each visited state insert an arbitrarily long (possibly empty) block of repetitions of its sole loop letter, or no block if there is no loop. Each strict-transition letter itself is a singleton block. This finite set of skeletons, ending at any safe state, represents every avoiding word uniquely, with only the loop-block lengths variable. All loops and strict transitions are those of the deterministic greedy automaton, so empty loops and identical letters in adjacent written blocks create no alternative reconstruction.

## Exact contribution of one weak order

Fix a skeleton. At the end of each U block, introduce the cumulative U count, and at the end of each D block the cumulative D count. Mark the count before the first block of either kind as 0, and identify the last count of each kind with a shared final variable $`n`$. If a kind is absent its final count is 0, so that skeleton contributes only at $`n=0`$, and only if there are no singleton blocks.

The constraints on these variables are:
- Each pair of consecutive counts of the same kind has a nonnegative difference for a loop block, or difference exactly 1 for a singleton.
- At each D-block end, its cumulative count is at most the U count at that time (which may still be 0).
- All counts lie from 0 to $`n`$.

These conditions are necessary and sufficient for a Dyck path: U blocks are rising, and checking the low endpoint of each D block is enough. An admissible assignment recovers each block length by subtraction.

Enumerate the finitely many weak total orders of all the variables, meaning ordered partitions into genuinely equal classes. Keep only the ones consistent with the non-strict inequalities and with 0 in the bottom class and $`n`$ in the top class. A difference constrained to equal 1 must link two **successive distinct** classes; if it does not, reject that order. If it does, mark that intervening gap as fixed at 1. This is the only further condition: every gap between other successive classes can be any independent integer at least 1. Let $`r`$ count all the gaps and $`f`$ count the gaps not fixed at 1. Then $`n`$ is their sum, so this weak order contributes $`x^r/(1-x)^f`$. A single class gives the term 1, which contributes only at $`n=0`$. No integer assignment occurs in two weak orders.

Sum over all skeletons and all accepted weak orders. The coefficient from a term with $`f>0`$ is $`\binom{n-r+f-1}{f-1}`$ for $`n\ge r`$, zero before that. A term with $`f=0`$ contributes only at $`n=r`$. For the eventual coefficient polynomial the degree is the largest $`f-1`$ with $`f>0`$, and the leading coefficient is the number of such terms at the highest $`f`$ divided by $`(f-1)!`$. If there are no such terms, the sequence is eventually zero. All formula coefficients are supplied without cancellation.

## Prior work and what is new

- Bacher, Bernini, Ferrari, Gunby, Pinzani, West (Discrete Math. 321, 2014): single-pattern
  enumeration; the number of Dyck paths avoiding one pattern is eventually polynomial with
  the asymptotics conjectured in the preprint (rational generating function, as recalled by
  Bean et al.).
- C. Bean, A. Bernini, M. Cervetti, L. Ferrari, *On the generating functions of
  pattern-avoiding Motzkin paths*, [arXiv:2108.03037](https://arxiv.org/abs/2108.03037)
  (2021): an algorithm giving a combinatorial specification and generating function for
  Motzkin paths avoiding an **arbitrary set** of patterns; since Dyck paths are the Motzkin
  paths avoiding $`H`$, it applies to Dyck multi-avoidance. Their structural theorem
  (rational in $`x`$ and the Catalan series) is proved for a single pattern only.
- What this writeup adds: for every finite pattern set, the generating function as an
  explicit positive sum of terms $`x^r/(1-x)^f`$, hence eventual polynomiality with degree
  and leading coefficient read off the terms. The method (bounded languages from a greedy
  automaton, lattice points counted by weak orders) is elementary and standard in spirit.

**Implementation:** [Code/dyck-multi-avoidance.py](checks/dyck-multi-avoidance.py) computes compressed tuples $`(r,f,\mathrm{multiplicity})`$ from the exact formula. Formal correctness is the counting argument, not the finite replay. As a minimal illustration, for the pair UUDD and UDUD the generating function is $`1+x`$: the smaller Dyck words are empty and UD; every Dyck word with at least two U steps contains one of the two order-two patterns.

## Reproducibility

SANITY-ONLY (the proof is the counting argument). The script needs the patterns as
arguments, e.g. from the repository root:
`python3 results/enumerative-combinatorics/wave-55-8-multiple-dyck-subsequence-avoidance/checks/dyck-multi-avoidance.py UUDD UDUD`
prints `[[0, 0, 1], [1, 0, 1]]`, i.e. the terms $`(r,f,m)`$ of $`m\,x^r/(1-x)^f`$, here
$`1+x`$ (well under a second; standard library only). Run without arguments it exits with
status 2 (argument `pattern` required). No brute-force comparison is bundled; in the
campaign the script's output was compared with direct enumeration of Dyck paths up to
semilength 10 for 35 pattern sets (no mismatch; see the review report).
