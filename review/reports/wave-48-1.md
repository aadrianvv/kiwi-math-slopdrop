---
id: Wave 48.1
rank: 143
path: self-posed/wave-48-1-disjoint-subsequence-quantitative/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — adds rates to the LP limit of Left to Solve PR #212387 (mo-87386, 2026-12-06); technique standard in online resource allocation (Talluri–van Ryzin 1998)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The deterministic one-pass packing of disjoint pattern occurrences with loss O(1+Δ_n) on every word and O(√n) expected regret for i.i.d. letters (also with unknown law) is correct; edits add a precise statement, the source question, and credits for the Left to Solve LP limit and the standard fluid-LP/doubling technique.
---

## 1. Statement reviewed

Fixed finite family F of words over a finite alphabet A; OPT(w) = maximum number of pairwise
disjoint subsequence occurrences of members of F in w; Λ(p) = resource LP optimum
max Σ x_P s.t. Σ_P m_a(P) x_P ≤ p_a, x ≥ 0; Δ_n = max_{t≤n,a} |N_a(t) − p_a t|.
(a) Given p, a deterministic one-pass algorithm outputs ≥ nΛ(p) − C_F(1+Δ_n) disjoint occurrences
on every word, and OPT ≤ nΛ(p) + #A·Δ_n. (b) For i.i.d. letters the expected regret is O_F(√n),
also when p and n are unknown (doubling runs with plug-in frequencies).
Source: MO 87386 (mangual, 3 Feb 2012; fetched via StackExchange API, 1 answer, 6 comments):
asks for algorithms and asymptotics for counting (disjoint) occurrences of translation-class
patterns in words. The entry is self-posed (category "Self-Posed Follow-Up"); the asymptotic
density itself is Left to Solve's. The MO patterns (translation classes over a finite alphabet)
are finite families of fixed words, so they are covered. The file now says this.

## 2. Correctness

Targeted read of the whole file; checked in full:
- Round-robin discrepancy: with tags k/π_j and Σπ_j = 1 (discard stage takes the slack), each
  stream count c_j satisfies π_jθ − 1 ≤ c_j ≤ π_jθ, hence θ − d ≤ s ≤ θ and |c_j − π_j s| ≤ d+1;
  with π = x_P/p_a ≤ 1 the stage count is within Δ_n + d + 1 = D of t·x_P. ✓
- Explicit spaced packing: at the time of stage-j ordinal u, the stage-(j+1) count is ≤ u + 2D, so
  ordinal u + ⌈2D⌉ + 1 comes strictly later; stages supply ≥ ⌊nx_P⌋ − ⌈D⌉ marks. ✓
- FIFO greedy dominance: k-th stage-j completion is the first stage-j mark after
  max(k-th stage-(j−1) completion, (k−1)-st stage-j completion); induction against the sorted
  positions of any competing packing restricted to stage marks. ✓
- Offline upper bound via a dual optimizer clipped to [0,1] (clipping keeps Σ_a m_a(P)y_a ≥ 1). ✓
- Doob L² for E Δ_n = O(√n). ✓
- Unknown law: plug-in from the previous run (length L/2), E‖p̂−p‖∞ = O(L^{−1/2}); discrepancy
  against p̂ ≤ discrepancy against p + ℓ‖p̂−p‖∞; Λ is 1-Lipschitz in ℓ¹ by the capped dual; the
  constant C is uniform in p̂ (depends only on stage counts); truncated last run and first run
  handled; geometric sum O(√n). ✓
No error found. Confidence medium only because the text is terse (the per-run constant
uniformity and the Σπ = 1 convention are implicit); both were checked.

## 3. Edge cases and hypotheses

p_a = 0 (all a discarded; patterns with x_P > 0 avoid a); patterns with repeated letters (one
stage per position, shares sum to m_a(P)x_P/p_a); negative bound counts as zero; n unknown.
The constant C depends on F through #F, max|P| and the number of stages per letter.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 87386 question, answer, comments | source | opened (StackExchange API) |
| Left to Solve mo-87386, PR #212387 | prior LP limit, values 1/5, 23/80 (not used in the proof) | page opened: Lean statement read (exact algorithm, LP limit `objectives F p`, 1/5, 23/80), dated 2026-12-06, statement check pending; PR on github.com not reachable from this environment |
| Left to Solve PR #140413 | statement PR | could not open (github.com unreachable) |
| Talluri–van Ryzin, Management Sci. 44 (1998) 1577–1593 (added) | context: fluid-LP / O(√n) paradigm | metadata via Crossref |
| Balseiro–Lu–Mirrokni, Oper. Res. 71 (2023) 101–119 (added) | context: unknown i.i.d. online allocation | metadata via Crossref |

Original "Prior check" paragraph (replaced by a pointer and the new section): "The current merged
statement and proof of MO87386 were inspected directly. They prove the exact recurrence and the
LP limit, including examples, but not a deterministic prefix-discrepancy bound or an online regret
guarantee. Searches of the associated research literature concern overlap or offline asymptotic
density; no matching one-pass guarantee located. Priority is not independently certified."
Original header credit: "One-pass prefix loss and sqrt(n) regret beyond public finite/LP baseline
(open-math-agents PR #212387)."

## 5. Prior work

Zenodo API (newest first): `87386` and `"87386"` (2 old irrelevant records), `"counting patterns
in a word"` (0), `description:"MathOverflow 87386"` (0), `title:"disjoint subsequences"` (0),
`title:(disjoint AND subsequence)` (0), `title:(packing AND subsequences)` (0), `title:(packing AND
words AND patterns)` (0), `mangual` (nothing relevant), free-text `"disjoint subsequences"
packing`, `"disjoint occurrences" pattern word packing`, `"disjoint copies" subsequence word
online` (top 25: no relevant record). arXiv API (by date): `abs:"disjoint subsequences"` (3:
shuffle squares, multiple twins, unrelated), `abs:"disjoint occurrences" AND abs:subsequence`,
`abs:packing AND abs:subsequences AND abs:words`, `abs:"subsequence" AND abs:"online" AND
abs:"regret"` (nothing relevant), `ti:"online resource allocation" AND abs:regret AND
abs:unknown` (general online allocation papers 2023–2026, no subsequence/order constraint),
`abs:"assemble-to-order" AND abs:fluid AND abs:regret` (0). No earlier quantitative or online
result for disjoint subsequence packing found. Classification NEW-EXTENSION: adds a deterministic
discrepancy bound and √n regret to Left to Solve's LP limit; the fluid-LP comparison, doubling
and Doob steps are standard and now credited.

## 6. Reproducibility

Pure proof; no computation used or bundled. Added a one-line Reproducibility section.

## 7. Changes made

- 72c7e13 [Wave 48.1] State the follow-up precisely and complete the prior-work credits

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "Exact algorithm, resource-LP limit and values 1/5, 23/80: Left to Solve PR #212387 (2026-12-06), not counted. Fluid-LP comparison with O(√n) loss and the doubling trick are standard in online resource allocation (Talluri–van Ryzin 1998; Balseiro–Lu–Mirrokni 2023). Retained: deterministic one-pass packing with loss O(1+Δ_n) on every word and O(√n) expected regret, also for unknown law."
- Rank 143: reasonable for a quantitative self-posed extension; no change requested.
