---
id: Wave 12.7
rank: 225
path: results/enumerative-combinatorics/wave-12-7-six-column-margins/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: KNOWN-RESULT — congruence part: Bala's full mod p^(2r) congruence (hence a(p) ≡ 90 mod p²) proved by O. Roland and Codex, manuscript of 29 Nov 2026 (public GitHub), Lean proof merged 2 Dec 2026; asymptotic with 1/n correction: no earlier match (classical lattice Edgeworth method)
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Kotesovec's asymptotic a(n) = √3·5^{5/2}/(128π^{5/2})·15^{3n}n^{−5/2}(1 − 145/(288n) + O(n^{−2})) and a(np^r) ≡ a(np^{r−1}) (mod p^{r+1}) are correctly proved; the congruence half is weaker than Bala's mod p^{2r} congruence already proved on 29 Nov 2026, and the entry's statement about the posted Lean proof was wrong and is corrected.
---

## 1. Statement reviewed

a(n) = number of 3n × 6 binary matrices with row sums 2 and column sums n (OEIS A172572, offset 1).
(i) a(n) = √3·5^{5/2}/(128π^{5/2}) · 15^{3n} n^{−5/2} (1 − 145/(288n) + O(n^{−2})) as n → ∞; (ii) for every
prime p and n, r ≥ 1, a(np^r) ≡ a(np^{r−1}) (mod p^{r+1}); with a(1) = 90 this gives a(p) ≡ 90 (mod p²).
Source (OEIS entry, fetched): Kotesovec's conjecture (26 Feb 2023) is exactly the leading term of (i); Bala's
conjectures (28 Oct 2024) are 1) a(p) ≡ 90 (mod p²) and 2) a(np^r) ≡ a(np^{r−1}) (mod p^{2r}). The entry
proves the first asymptotic (plus the 1/n term), Bala 1), and only the exponent r+1 of Bala 2), and says so.
Catalog line "Both selected scopes are proved … A different higher prime-power congruence remains open" —
the last clause is no longer true (proved elsewhere, §5). The file had no Scope & Prior-Work Credit line;
one was added. No Lean badge.

## 2. Correctness

Congruence (read in full): R = (P^p − P(x^p))/p is integral (Frobenius) and has no exponent vector
≡ 0 (mod p) coordinatewise (such a monomial of P^p needs p copies of one multilinear monomial, coefficient
1, cancelled by P(x^p)) ✓. In (P(x^p) + pR)^b, b = kp^{r−1}: h = 0 gives the lower term exactly ✓; h = 1
term vanishes identically at x^{p^rα} ✓; h ≥ 2 has valuation ≥ r−1+h−v_p(h) ≥ r+1 except p = h = 2 ✓;
p = 2, h = 2: r = 1 has the factor 4 directly; r ≥ 2 has valuation r + v_2(k) and the remaining coefficient
is even, since mod 2 it equals [x^{2^{r−1}α}] R(x)P(x²)^{(b−2)/2} (the text leaves implicit the step
P^{b−2} ≡ P(x²)^{(b−2)/2} mod 2, valid as b − 2 is even), which is 0 by the support property ✓. a(n) =
[x^{(n,…,n)}] e₂(x)^{3n}, k = 3n, α = (n,…,n) ✓; a(1) = 90 ✓.
Asymptotic (estimates checked in full): Σ = C(I − J/m) on d = m−1 coordinates, det Σ = C^d/m (eigenvalues
C^{(d−1)}, C/m) ✓; difference vectors generate Z^d so 0 is the only maximal-modulus point of the
characteristic function on the torus ✓; leading term √m/(2πTC)^{d/2}; with m = 6, k = 2, C = 4/15, T = 3n
this gives √3·5^{5/2}/(128π^{5/2}) n^{−5/2} times 15^{3n} ✓. Edgeworth term at the centre
E κ₄(Z)/24 − E κ₃(Z)²/72, Z ~ N(0, Σ^{−1}) ✓; Y^TΣ^{−1}Y = d (Σ^{−1} = (I+J)/C, restoring the m-th
coordinate) ✓; E κ₄ = 3d² − 3d(d+2) = −6d ✓; Isserlis E X³W³ = 9abc + 6c³ gives 9d²EU + 6EU³ with EU = 0 ✓;
U = (J₀ − k²/m)/C = −5/2, 5/4, 5 with probabilities 6/15, 8/15, 1/15, EU³ = 25/8 ✓; correction
−5/4 − 25/96 = −145/96 per T, −145/(288n) ✓. Error control (Gaussian tail outside T^{1/30}, degree-5 cumulant
expansion, odd half-integer orders vanish) is standard and adequately sketched.
Recomputed: exact a(n), n ≤ 75 (independent formula, agrees with the OEIS b-file);
n²(a(n)/main − 1 + 145/(288n)) = 0.1322, 0.1332, 0.1337, 0.1339, 0.1340 at n = 5, 10, 20, 40, 75 (bounded,
converging — confirms the 1/n coefficient); a(p) ≡ 90 (mod p²) for p ≤ 73; Bala's mod p^{2r} for all 171
admissible (n, p, r) with np^r ≤ 75. No issue found.

## 3. Edge cases and hypotheses

p = 2 handled separately ✓ (the only exceptional valuation case); p = 3, 5 (dividing 90 or 15) need no
special care in the proof and pass numerically. r = 1 with p = 2 ✓. Offset 1 ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| OEIS A172572 | conjectures | entry and b-file fetched |
| "posted Lean proof", lefttosolve2/open-math-agents PR #123322 | (was cited as covering only the recurrence) | statement file `statements/oeis-a172572.lean` read (blobless clone of the public repo): theorem `main` is recurrence ∧ a(p) ≡ 90 [ZMOD p²] ∧ Bala mod p^{2r}; proof file ends with `OMA.solution`, no `sorry`; PR page via WebFetch (opened 29 Nov, merged 2 Dec 2026). Sentence corrected |
| Roland–Codex manuscript, commit a07a596 (added) | — (stronger congruence) | markdown source downloaded and read in full |
| Kauers–Koutschan, JIS 26 (2023), arXiv:2303.02793 (added) | context (recurrence) | metadata (cited by OEIS and He's note); not opened |
| He, Zenodo 24807295 (added) | — | PDF downloaded and read in full |
| Bhattacharya–Rao 1976 (added, method credit) | classical lattice Edgeworth expansion | not opened; cited generically (no theorem number) |

## 5. Prior work

Queries: arXiv API `abs:"A172572"` (0), `abs:Bala AND abs:congruences` (3; Kallat's proofs for A158690,
A028342 and weighted permutation sequences — other sequences), `abs:"row sums" AND abs:"column sums" AND
abs:congruence` (1, unrelated), `abs:"Gauss congruences" AND abs:supercongruence AND abs:"constant term"` (0).
Zenodo API: `"A172572"` (0), `Kotesovec AND "six columns"` (0), `Bala AND congruence AND "column sums"` (0),
`"row sums" AND "column sums" AND "binary" AND asymptotic` (0), `"six-column"` (31; only He 24807295 relevant;
24410609/24484265 are other Hardin sequences), `Kotesovec AND conjecture AND asymptotic AND binary` (1: an OEIS
core-entries report, unrelated). isitsolved.com search "A172572" (0). GitHub: the entry's own Lean link led to
lefttosolve2/open-math-agents PR #123322 and, from it, parent PR #65058 (merged 29 Nov 2026: statement file)
and issue #81667.

Findings:
- **O. Roland and Codex, "Two congruences for binary matrices with six columns"**, dated 29 November 2026,
  public at github.com/IntelligentRebel/open-math-agents commit a07a596 (publications/roland-codex/
  bala-six-column-matrices/), announced in issue #81667 opened 29 Nov 2026 (displayed date; exact UTC not
  available, the GitHub API being blocked here — any time zone keeps it before 2 Dec). Theorem: a(np^r) ≡
  a(np^{r−1}) (mod p^{2r}) for all primes, hence a(p) ≡ 90 (mod p²). Method: Legendre valuations of the
  edge-multiplicity multinomials (3N)!/Π k_e!, a two-carries lemma, and a block-product congruence U(Qh) ≡
  U(Q)^h (mod Q²), p = 2 separately. It contains the entry's congruence (ii) as a special case and Bala 1)
  verbatim. Not refereed here; the statement is consistent with all checked data.
- **Lean proof**, PR #123322 (opened 29 Nov, merged 2 Dec 2026): recurrence and both Bala congruences.
- **He, Zenodo 24807295** (single version, created 2026-12-04 01:35 UTC): proves the Kauers–Koutschan
  recurrences (Conj. 6 for A172572, Conj. 7 for A172671) via the Gaussian moment formula
  a(n) = (3n)!/(n!)^6 L(He_n^6). Shared with the entry: the sequence and the representation as a coefficient
  of e₂(x)^{3n} (the entry's P). Nothing else: no asymptotic, no congruence.
- **Asymptotic**: no earlier proof found; it is a direct application of the classical multivariate lattice
  local limit theorem with first Edgeworth correction.
Classification: **KNOWN-RESULT** for the congruence half (weaker than a 29 Nov 2026 public written proof);
the asymptotic with its 1/n term is the part not in earlier work (NO-EARLIER-MATCH, routine method). The
proof file now says this.

## 6. Reproducibility

No bundled check before. Added `checks/check_a172572.py` (Python 3, `mpmath`): exact a(n) from the Hermite
moment formula (brute force for n ≤ 2), congruence checks and the asymptotic residual.
`python3 results/enumerative-combinatorics/wave-12-7-six-column-margins/checks/check_a172572.py 75` → passes
all assertions, residual column 0.1322 … 0.1340; 5.4 s. Values agree with the OEIS b-file (n ≤ 75; checked
separately). SANITY-ONLY.

## 7. Changes made

- 6998aee [Wave 12.7] Correct the Lean-proof sentence, credit the earlier congruence proof, add check

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` scope/credit (and `RANKING.md` blurb): "Kotesovec's asymptotic for A172572 proved with first correction −145/(288n) (lattice Edgeworth expansion). The congruence a(np^r) ≡ a(np^(r−1)) mod p^(r+1), giving a(p) ≡ 90 mod p², is weaker than Bala's mod p^(2r) congruence already proved by O. Roland and Codex (manuscript 29 Nov 2026) and in a Lean proof (lefttosolve2/open-math-agents PR #123322, merged 2 Dec 2026)."
- Status icon ⬜→⚙️.
- `review/ZENODO-OVERLAPS.md` row 131: confirmed — He 24807295 (single version, 4 Dec 2026 01:35 UTC) shares only the sequence and the row-polynomial representation.
- Rank 225: half of the entry (the congruence) is known in stronger form; move down.
- The Roland–Codex manuscript and the open-math-agents repository may bear on other OEIS-conjecture entries (Bala congruences); worth a check by the coordinator.
