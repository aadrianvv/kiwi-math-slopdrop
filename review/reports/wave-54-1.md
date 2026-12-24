---
id: Wave 54.1
rank: 183
path: partials/wave-54-1-semimagic-quadratic-modulus-error/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — leading term, lower bound and the quadratic error (the lead file's theorem) are in M. Öztürk's preprint of 6 Dec 2026 (GitHub, first commit 14:50 UTC), Thm 1 and §5; the O(m) error of the supporting file is only in the entry
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: B_m(n,d) ≤ (m−1)⌊2n/m⌋+1+4300m (and the quadratic bound of the lead file) are correct; the lead file's quadratic bound is Öztürk's §5 of 6 Dec 2026 by the same rounding, so only the linear additive error is the entry's own, and the title overstates.
---

## 1. Statement reviewed

$`B_m(n,d)`$ = largest least number of $`\mathbb Z/m`$-weighted permutation matrices summing to an
$`n\times n`$ semimagic matrix over $`\mathbb Z/m`$ with common sum $`d`$. Claims: (1) lead file:
$`B_m(n,d)\le(m-1)(\lceil2n/m\rceil+9)+8(m-1)(m-2)`$; (2) supporting linear-balance file:
$`B_m(n,d)\le(m-1)\lfloor2n/m\rfloor+1+4300m`$; (3) for $`n\ge m`$, $`B_m(n,d)\ge\lceil(2-2/m)(n-1)\rceil`$.
(An intermediate $`(m-1)\lfloor2n/m\rfloor+1+180m\lceil\log_2m\rceil`$ is superseded.)

Source: MO 518449 is Öztürk's question (5 Dec 2026 17:01 UTC) on the modulus-3 case. The
general-modulus question is Gerry Myerson's comment on it (5 Dec 2026 22:03 UTC): "the harder
question of finding a sharp upper bound". The entry described the question itself as Myerson's;
I added a Statement section quoting the comment and stating what is and is not settled (the
sharp finite maximum is not). The title "Quadratic rather than cubic modulus error" names the part
that is Öztürk's; the catalog scope ("uniform additive O(m)") is accurate. No Lean badge.

## 2. Correctness

Read in full: the iterated rounding of Step 1 (both the 8-threshold and the 24-threshold version),
the Step 2 block completion, the signed transport lemma, and every bound in the linear-balance
file.
- Rounding: each option has total coefficient ≤ 4 (≤ 12 with the T-aggregated constraints, 3 per
  hit per line); protected equations ≤ 4F/9 (12N/25) plus ≤ F/2 cell equations < F, so a null
  direction exists; a released constraint drifts by at most its remaining active weight ✓.
- Step 2: $`0\le h_r\le16`$ for $`r\ge2`$, $`h_1\ge8(m-1)(m-2)=16\sum(m-r)`$, $`z\ge0`$ and integral
  (weighted residue of the deficit ≡ 0), deficit = Σ h_r(e_r+(m−r)e_1)+z·m e_1, quotas linear so row
  and column totals agree, Hall decomposition of each $`P_r`$-regular colour matrix ✓. Length sum
  checked ✓.
- Signed transport: $`A=g^++\overline{g^-}`$, $`D=g^-+\overline{g^-}`$ residue-zero, $`A-D=g`$,
  $`\|A+D\|_1=\|g^+\|+3\|g^-\|`$; final line vector $`F+\sum R_j(A_j+D_j)`$ is common to all lines ✓.
- Linear file: anchors $`s\le2\sqrt m+L`$, $`L\le2\sqrt m`$, $`sL\le8m`$ ✓; $`T`$ preserves the
  weighted sum, digits distinct anchors ✓; $`|\delta|\le1+24+1=26`$, $`|T\delta|\le2+24+1=27`$ ✓;
  $`q=\sum t y_t/m`$ integral, $`|q|\le27s`$ ✓; carry recursion $`t_i=(x_i+t_{i-1})/2`$ integral and
  $`|t_i|\le81s`$ ✓ (also when $`m`$ is a power of two, $`b^*_{L-1}=2`$); costs
  $`27s(1+3L)+405s(L-1)+27s(L+1)\le513sL\le4104m`$, first stage ≤ 182m, reference ≤ (m−1)⌊2n/m⌋+m ✓.
  All coefficients are fixed integer-valued linear functions of δ, which is what the transport
  totals need ✓.
- Lower bound: designated-cell count $`L+L_r\ge2(n-1)`$ summed over $`r`$ ✓, for any $`d`$.
- Independent check (scratch BFS over all semimagic matrices, every $`d`$): $`n=3`$, $`m=2..7`$ and
  $`n=4`$, $`m=2,3`$; the lower bound holds for each $`d`$ (e.g. $`B_3(4,d)=6,5,5`$ ≥ 4) and the
  maxima agree with Öztürk's $`B_m(3)=6-\lceil6/m\rceil`$ and $`B_3(4)=6`$.

No issue found.

## 3. Edge cases and hypotheses

$`m=2`$ (only colour 1; $`P_1=P+c`$) ✓; $`m`$ a power of two ✓; $`n<m`$: the upper bounds hold but
exceed the trivial $`(m-1)n`$; the lower bound is stated only for $`n\ge m`$ ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Öztürk, *Permutation length of semimagic matrices modulo m*, preprint 6 Dec 2026 (GitHub) | leading term, lower-bound construction, §5 quadratic rounding | repository cloned; paper read in full; git log: first commit of the paper 2026-12-06T14:50Z, no later commits |
| Leep–Myerson, Amer. Math. Monthly 106 (1999) §9 | baseline (m−1)n (added) | as reported in Öztürk's literature notes; not opened |
| Hall's theorem, transport lemma | regular decomposition | standard |
| MO 518449 and comments | source | API: question, revisions, comments read |

## 5. Prior work

Queries: arXiv `abs:semimagic AND abs:permutation` (0), `abs:"semi-magic" AND abs:permutation` (2,
unrelated), `abs:"permutation matrices" AND abs:"Z/mZ"`, `abs:"permutation length" AND
abs:semimagic`, `all:semimagic AND all:modulo` (0), `au:Brualdi AND au:Meyer` (unrelated); Zenodo
`semimagic` (27), `"semimagic matrices"` (1), `"semi-magic" AND "permutation matrices"` (2),
`"permutation matrices" AND Myerson` (1), `"Marriage, Magic, and Solitaire"` (1), `518449` (0),
`semimagic AND modulus` (0); MO search `semimagic`, `semi-magic`; two web searches (modular
permutation decomposition; Brualdi–Meyer mod k).
Findings: Öztürk's preprint (6 Dec 2026, 14:50 UTC, in the window) contains Theorem 1
($`B_m(n)\le(m-1)(2\lfloor n/m\rfloor+2m)+4m(m-1)^2`$, lower bound, limit $`2-2/m`$) and §5 "Sparse
rounding variant" with bound $`2(m-1)n/m+8(m-1)+16(m-1)^2`$ by the identical rounding (weights $`1/m`$,
coefficient ≤ 4, release at weight 8). So the lead file's theorem is PARALLEL-WORK; the completion
step differs. Nothing found with error below $`O(m^2)`$; the $`O(m\log m)`$ and $`O(m)`$ bounds are only
in the entry. Later records: T. Bakhodirkhodzhaev, Zenodo 25085193 (created 2026-12-12 00:10 UTC,
after release) gives the exact value ⌈4n/3⌉ for m = 3, n ≥ 6 — the sharp answer for m = 3 only; Z.
He, Zenodo 24914733 (7 Dec) is about positive integer decompositions, unrelated. Brualdi–Meyer
(LAMA 2018) treat generating sets / modular Hilbert numbers (abstract level), not this length.

## 6. Reproducibility

From the entry directory, clean worktree: `python3 checks/semimagic_round_transport.py` (2 s,
"48 instances verified by rational arithmetic"), `python3 checks/semimagic_binary_balance.py`
(10 s, "1322 signed residue-zero vectors and 60 entire matrices passed exactly"),
`python3 checks/semimagic_linear_balance.py` (55 s, "66 entire matrices passed exactly, including
transport and Hall reconstruction"); all exit 0, matching the baseline. Code read (linear check):
implements the construction for n ≤ 3 and asserts the δ, y bounds, transport feasibility and exact
reconstruction. SANITY-ONLY. Added a Reproducibility section to the proof file.

## 7. Changes made

- de07c98 [Wave 54.1] Add statement, credit and replay sections

## 8. Open gaps and coordinator requests

No gap. Requests:
- Overlap notice for M. Öztürk, *Permutation length of semimagic matrices modulo m*, preprint
  dated 6 Dec 2026 (GitHub repository MstfOztrk/semimagic-permutation-length, first commit of the
  paper 6 Dec 2026 14:50 UTC), Theorem 1 and §5.
- Title: "Linear modulus error for semimagic permutation length" (the quadratic bound is Öztürk's).
- `catalog.tsv` scope/credit: "Myerson's general-modulus comment on MO 518449: B_m(n,d) ≤ (m−1)⌊2n/m⌋+1+4300m, an O(m) additive error; leading term 2−2/m, lower bound and the O(m²) rounding bound are in M. Öztürk's preprint of 6 Dec 2026 (Thm 1, §5); exact finite maximum open."
- `RANKING.md` blurb: "Semimagic matrices mod m: permutation length (2−2/m)n + O(m), improving the O(m²) error of Öztürk's 6 Dec 2026 preprint (which has the leading term and the quadratic bound); the sharp finite maximum stays open."
- Rank 183 is reasonable or slightly high: the new content is a constant-order improvement of an error term in a same-week preprint.
