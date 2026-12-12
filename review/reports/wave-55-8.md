---
id: Wave 55.8
rank: 87
path: results/enumerative-combinatorics/wave-55-8-multiple-dyck-subsequence-avoidance/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — single-pattern case Bacher et al. (Discrete Math. 2014); an algorithm for arbitrary pattern sets (Motzkin, hence Dyck) is Bean–Bernini–Cervetti–Ferrari arXiv:2108.03037; the explicit Σ x^r/(1−x)^f form and eventual polynomiality for every set not found
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The skeleton/weak-order proof that Dyck paths avoiding any finite set of subsequence patterns have generating function Σ x^r/(1−x)^f (hence eventually polynomial counts) is correct and the script agrees with brute force; credit to Bean et al.'s arbitrary-set algorithm and replay instructions were added.
---

## 1. Statement reviewed

For every nonempty finite set P of nonempty words over {U,D}, the generating function by
semilength of Dyck paths containing no element of P as a (not necessarily consecutive)
subsequence equals a finite sum Σ x^{r(ω)}/(1−x)^{f(ω)}, 0 ≤ f ≤ r, computable from a greedy
automaton and weak orders; hence the counts are eventually a polynomial in n, with degree and
leading coefficient read from the terms. Source: Bacher–Bernini–Ferrari–Gunby–Pinzani–West,
*The Dyck pattern poset*, Discrete Math. 321 (2014) 12–23, which the entry says asks for
enumeration under two or more patterns. I could not open the journal version (ScienceDirect
403, HAL bot-blocked, Florence repository restricted); the four-author arXiv preprint
1303.3785v1 (opened, read) ends with a single-pattern asymptotic conjecture and poset-structure
questions and does not contain the multi-pattern question, so the quoted open problem is
unverified (a note was added in the file). The theorem is proved as stated.

## 2. Correctness

Read in full. Greedy progress automaton: at each safe state the next required letter of any
incomplete pattern is not a self-loop, so at most one loop letter; strict transitions raise
the progress sum, so skeletons are finite; determinism gives a unique skeleton per avoiding word.
Counting: cumulative U and D counts at block ends, with loop differences ≥ 0, singleton
differences = 1, D-block ends ≤ current U count (sufficient for the Dyck condition since U blocks
only rise), final counts = n. Each integer solution lies in exactly one weak order; a
difference-1 constraint must join successive classes and fixes that gap; free gaps are ≥ 1, so
each accepted weak order gives x^r/(1−x)^f. Coefficient C(n−r+f−1, f−1) for n ≥ r; all terms
positive, so the degree and leading coefficient statements hold. Edge cases (absent kind,
single class, empty pattern, empty set) handled as stated.

Reviewer cross-check of the bundled code (scratch script, not bundled): for 35 pattern sets
(10 hand-picked including {UUDD, UDUD}, {UDU, UUDD}, {DU}, and 25 random sets of 1–3 words of
length 1–6) the series from `generating_terms` matched brute-force enumeration of Dyck paths for
semilength n ≤ 10 (0 mismatches).

## 3. Edge cases and hypotheses

{UUDD, UDUD}: 1 + x (checked). Non-Dyck patterns such as DU (only U^nD^n avoids it: count 1 for
all n, GF 1/(1−x)) are covered. Patterns with a letter never used by a Dyck path do not occur
(both letters always used for n ≥ 1).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Bacher et al., Discrete Math. 321 (2014), doi 10.1016/j.disc.2013.12.011 | source question; single-pattern results | journal text not accessible; metadata (six authors, arXiv 1303.3785) confirmed via Semantic Scholar/OpenAlex; arXiv v1 read |
| HAL hal-00989619 link in the file | same | could not open (bot protection) |
| Bean–Bernini–Cervetti–Ferrari, arXiv:2108.03037 | added: arbitrary-set algorithm (Motzkin ⇒ Dyck via H) | opened, §§1–2 and §4 read |

## 5. Prior work

Queries: arXiv API `abs:"Dyck paths" AND abs:avoiding AND abs:patterns AND abs:subsequence`,
`abs:"Dyck pattern poset"`, `abs:"pattern-avoiding Dyck paths"`, `abs:"Dyck paths" AND abs:"set
of patterns"`; web searches for the source's open problems and for "Dyck paths avoiding several
subsequence patterns generating function rational". Closest: Bean et al. (2021) give an
algorithm for the generating function of Motzkin paths avoiding an arbitrary set of patterns
(so for Dyck paths, adding H), with rationality over x and C(x) proved only for one pattern;
Bacher et al. for one Dyck pattern; Bernini et al. arXiv:1910.00299 (intervals, not avoidance).
No statement of eventual polynomiality / the Σ x^r/(1−x)^f form for arbitrary sets found.
NEW-EXTENSION of the single-pattern results; credit to Bean et al. added (it was missing).

## 6. Reproducibility

Baseline exit 2 is the missing argument (listed in ARCHIVE-REQUESTS §C). Command with
arguments documented: `python3 …/checks/dyck-multi-avoidance.py UUDD UDUD` → `[[0, 0, 1],
[1, 0, 1]]` (exit 0, < 1 s). The script does not include a brute-force test; my comparison
above (35 sets, n ≤ 10) passed. SANITY-ONLY.

## 7. Changes made

- 13bc1bf [Wave 55.8] Credit Bean-Bernini-Cervetti-Ferrari, add prior work and replay sections
- (this commit) [Wave 55.8] Add review report

## 8. Open gaps and coordinator requests

- The source's multi-pattern question could not be checked in the journal text; someone with
  access should confirm the "concluding open problems" wording of Discrete Math. 321 (2014).
- `catalog.tsv` credit column: "Cites Bacher–Bernini–Ferrari–Gunby–Pinzani–West (Discrete Math. 2014; arXiv:1303.3785 is the four-author preprint). Single-pattern case prior; an algorithm for arbitrary pattern sets (Motzkin, hence Dyck) is Bean–Bernini–Cervetti–Ferrari arXiv:2108.03037. New: explicit Σ x^r/(1−x)^f form and eventual polynomiality for every set."
- `ARCHIVE-REQUESTS.md` §C: the script runs with pattern arguments; the command is now documented in the proof file.
- Rank 87 looks reasonable.
