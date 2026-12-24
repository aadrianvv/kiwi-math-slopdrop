---
id: Wave 50.4
rank: 168
path: results/enumerative-combinatorics/wave-50-4-binary-clustered-nice-position-counts/PROOF.md
date: 2026-12-12
verdict: SCOPE-CHANGED
correctness_basis: targeted read
scope_change: Conjectures 1–3 of Giuliani–Lipták–Masillo only (Conjecture 3 for n ≥ 4); the claimed fixed-k finiteness (Conjecture 4) rests on an unbundled companion note and is removed from the scope
prior_work: NO-EARLIER-MATCH — source ICTCS 2022 Props 4–7 and Giuliani's 2023 thesis (proof of Prop 6) credited; no later proof of Conjectures 1–3 found
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 1
open_gaps: 0
confidence: high
depends_on: none
summary: The proofs of Conjectures 1–3 (H_n(1) = n, H_n(2) ∈ {0,1}, and the two maximisers b²aⁿ⁻² and bⁿ⁻¹a) are correct after writing out the attainment step for r = 2; the header and catalog also claimed Conjecture 4, whose proof is not in the repository.
---

## 1. Statement reviewed

Binary fully clustered words using both letters (aˢbⁿ⁻ˢ, bʳaⁿ⁻ʳ, 1 ≤ s, r ≤ n−1); position i ∈ [0, n]
is nice if inserting the least sentinel $ before w_i yields the BWT of some v$, i.e. the stable-rank
permutation is one (n+1)-cycle. H_n(k) = number of such words with exactly k nice positions. Proved:
(1) H_n(1) = n for n ≥ 2; (2) H_n(2) = 0 for even n ≥ 8 and = 1 for odd n (the word b^{(n+1)/2}a^{(n−1)/2});
(3) for n ≥ 5 (also n = 2, 4) max_w h(w) = ⌈n/2⌉, attained only by b²aⁿ⁻² and bⁿ⁻¹a; C3 fails at n = 3.

Source: Giuliani–Lipták–Masillo, ICTCS 2022, CEUR-WS 3284 paper 4242 (opened, §§2, 4 read): Conjectures
1–3 exactly as the entry quotes; Conjecture 4 (Table 2: no binary word longer than n_k = 6k − 8 with k nice
positions) is a separate numeric conjecture; thesis §5.6.2 states its qualitative form "for every k ≥ 3
there exists n_k …". Scope problem: the header scope line ("retained scope is full binary classification
and qualitative fixed-k finiteness") and the catalog/RANKING row ("Conjectures 1–4 … plus qualitative
finiteness at each fixed k ≥ 3") claim C4, but the file only mentions "the companion finiteness note
also proves … Conjecture 4"; no such note exists in the repository or in its history (checked `git log
--all` for the path and a repository-wide grep). Scope restricted to C1–C3 in the header; the sentence
is kept with a campaign note. No Lean badge.

## 2. Correctness

Targeted read of the whole file; recomputed the following:
- Augmented permutation R_r P_{(r,i)} and the second form G(0 1 … i): consistent with the bundled
  rank computation (asserted identities pass to n = 80); minimum d = gcd(n, r) and parity rule ✓.
- Reflection S_{N−r} = N − S_r via inversion/conjugation ✓; max S_r = N − gcd(n, r−1) ✓.
- Central witnesses r ± (D−1): the interval has one point per residue class mod D; multiplying by a
  cycle through one point of each cycle merges them ✓.
- Claim 2 even part: d + d' = n − 1 forces d = a, d' = b, a | b+1, b | a+1, hence n ≤ 6 ✓; one of d, d'
  is even for even n ✓. Odd part with d = d' = 1: r = D, N = 2r is exactly Prop. 7's word ✓; n = 3, 5
  from the computation ✓.
- Claim 3: parity bound ✓. Even n: D ≥ 3 ⇒ r missing; D = 1 ⇒ the two length-3 intervals have the same
  first-return 3-cycle T, and one of the opposite P-cycles is T⁻¹ ✓. Odd n: D = 1, D ≥ 3 (odd/even r) ✓;
  D = 2: first return on a 6-interval is ±2 mod 6 because a rotation with one cycle visits three
  consecutive points in monotone cyclic order (checked: t₁ = s⁻¹ mod M, order depends on t₁ < M/2);
  P = ±1, so one product is ±3 (three 2-cycles) ✓; reduction to r = 4 and the encounter times 0,
  (M−1)/2, M−1 for rotation by −2 on odd M ✓; n = 5, 7 exceptions ✓.
- **Repair (1).** "The source already verifies attainment by r = 2 and r = n−1": the source gives only a
  pseudo-cycle sketch (the step "leaving all the remaining positions available" is asserted). Added a
  complete proof with the entry's own first-return lemma: for I = [2, i], T(k) = k−2 (k ≥ 4), T(3) = i,
  T(2) = i−1 for both parities of N, so T∘P is the single cycle i → i−1 → … → 2 → i. Nothing downstream
  changes (it is the attainment half of Claim 3).
Independent recomputation (scratch, forward stable-rank permutation, all 2n − 2 words including
ascending ones, 2 ≤ n ≤ 40): H_n(1) = n, H_n(2) as claimed, max = ⌈n/2⌉ attained exactly twice for
n ≥ 4; n = 3 gives {1: 3, 2: 1}, confirming the C3 exception.

## 3. Edge cases and hypotheses

n = 1 (no word uses both letters) and n = 3 (C3 false) are stated; n = 2, 4, 6 even cases of C2 are
outside the conjecture's range. Position 0 is never nice. Convention "$ smallest" and insertion
"before w_i" match the source.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Giuliani–Lipták–Masillo, ICTCS 2022 (CEUR 3284, 4242) | conjectures; Lemma 5, Props 4–7 | opened and read §§2, 4 |
| S. Giuliani, PhD thesis, Verona 2023, §5.6 (Prop. 33 = Prop. 6 with proof) (added) | proof of d+2 nice | opened; §5.6 read |
| Likhomanov–Shur (CSR 2011) | BWT-image characterisation | as quoted in the source; not opened |
| Giuliani–Lipták–Rizzi, arXiv:1908.09125 (added) | definition of nice positions | arXiv metadata |

## 5. Prior work

arXiv API: `abs:"nice positions"` (3, unrelated), `abs:"fully clustered"` (7, unrelated),
`abs:"Burrows-Wheeler" AND abs:dollar` (1: 1908.09125), `abs:BWT AND abs:clustered` (6: Fici et al.
unclustered BWTs 2508.20879 / CPM 2026 — different problem, opened; Kumallagov 2606.01267 — unclustered
extremal problem), Lipták author list (no follow-up on nice positions). Zenodo API: `"nice positions"`
(0), `description:"nice position"` (0), `description:"fully clustered"` (1, unrelated),
`description:BWT AND description:dollar` (0), `description:Giuliani AND description:Masillo` (0),
`title:"Burrows-Wheeler"` (3, unrelated), `description:"BWT image"` (0). Web search (one query) returned
only the source, the thesis and the unclustered-BWT papers. No OEIS sequence applies.
Classification NO-EARLIER-MATCH (with the source's partial results credited).

Remark for the coordinator (not added to the file): Claim 1's identity min S_r = gcd(n, r), together
with min S = n for ascending words, immediately gives the binary case of the thesis's Conjecture 5
(d is a smallest nice position of some fully clustered binary word of length n iff d | n).

## 6. Reproducibility

From the entry directory, clean worktree, Python 3.13:
- `python3 checks/check-binary-clustered-conjectures.py` → "173800 independent binary rank comparisons
  passed", exit 0, 0.5 s. Read: sorts the sentinel-augmented word (stable), follows the inverse
  permutation from 0; asserts the counts, the extremisers, reflection, min/max, central witnesses and
  Prop. 6 for 2 ≤ n ≤ 80. Tests the claims, not a proxy. Theorem-critical only for n = 3, 5 in Claim 2.
- `python3 checks/check-binary-clustered-trimming.py` → "83092 trimming checks and 11544 large-gcd checks
  passed", exit 0, 1.1 s. Tests lemmas of the absent Conjecture 4 note; not used by this proof.
Both match `review/replay-baseline.tsv`. Added a Reproducibility section with commands, outputs, roles.

## 7. Changes made

- f670159 [Wave 50.4] Restrict scope to Conjectures 1-3, state the theorem, complete the attainment step

## 8. Open gaps and coordinator requests

No open gap in the C1–C3 proof. Requests:
- `catalog.tsv` scope column: "Giuliani–Lipták–Masillo ICTCS 2022 binary Conjectures 1–3: exact counts of fully clustered binary words with one and two nice positions, and the two maximisers of the nice-position count (n ≥ 4; Conjecture 3 is false at n = 3). Conjecture 4 (fixed-k finiteness) is not proved here."
- `catalog.tsv` credit column: "Credits ICTCS 2022 Lemma 5 and Props 4–7 (Prop 6 proved in Giuliani's 2023 thesis) for the ascending, single-b, minimum and two-witness cases; reflection, central witnesses and missing-position arguments are new."
- `RANKING.md` blurb: "Giuliani–Lipták–Masillo ICTCS 2022 binary Conjectures 1–3: exact nice-position counts and the two maximisers (Conjecture 3 fails only at n = 3); Conjecture 4 not covered."
- `ARCHIVE-REQUESTS.md`: ask for the "companion finiteness note" for Conjecture 4 that the entry and `checks/check-binary-clustered-trimming.py` refer to.
- Rank 168: with Conjecture 4 removed the content is three conjectures from a workshop paper; leave or move slightly down.
