---
id: Wave 10.1
rank: 177
path: results/graphs-and-algorithms/wave-10-1-gessel-noncomplementary-unlabeled/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — same question answered by an exact Burnside formula over signed partitions in Z. He, Zenodo 24859268 (created 2026-12-05 10:13 UTC), values to n=6; recursion route and values n=7..10 only in the entry
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The signed-partition recursion and Burnside sum correctly count unlabeled graphs with no complementary open neighbourhoods (1,1,1,3,7,24,108,788,9930,237561,10954051); He's Zenodo note of 5 Dec 2026 answers the same Gessel question with an equivalent formula and the same values through n=6.
---

## 1. Statement reviewed

Graphs on $V$, open neighbourhoods; $v\ne w$ complementary if $N(v)=V\setminus N(w)$ (forces $v\sim w$);
equal neighbourhoods and disconnected graphs allowed. $a_n$ = number of isomorphism classes on $n$
vertices with no complementary pair. Claim: $a_n=\sum_\lambda z_\lambda^{-1}C(\sigma_\lambda)$ with
$C(\sigma)=\sum_{\pi\ \sigma\text{-inv}}R(\bar\sigma,+)$ and $R$ given by the signed-partition
recursion $R(\sigma,d)=F(\sigma,d)-\sum_{\pi\text{ nondiscrete}}R(\bar\sigma,\bar d)$,
$F=2^{\#\text{pair orbits}}$ or 0.

Source: Gessel, ECA 2(2) (2022) #S3I8, p. 3, question (3) (PDF opened): labeled EGF
$G(\frac12\log(2e^x-1))$ by inclusion–exclusion; "I have no idea how to count" the unlabeled ones. The
convention (open neighbourhoods, complement in the full vertex set) is confirmed: brute-force labeled
counts under it are 1,1,1,5,33,629,21937, equal to the coefficients of Gessel's EGF (sympy) and to
Gessel's slide values. The entry answers the question in the sense of an exact all-order formula;
neither it nor He gives a generating function. The file had no explicit theorem or values: I added a
Statement section with the formula and the computed values. No Lean badge.

## 2. Correctness

Read in full (the whole argument is short):
- $F(\sigma,d)$: along an unordered-pair orbit the sign constraint multiplies by $d_id_j$; product −1 ⇒
  no fixed matrix, else 2 choices per orbit; diagonal unconstrained. ✓
- Decomposition $S_{ij}=u_iu_jQ_{B(i)B(j)}$: derived $S_{ij}=u_iS_{r(i)j}=u_iu_jS_{r(i)r(j)}$; $Q$ has
  unit diagonal; rows of $S$ in different blocks are proportional iff the corresponding $Q$ rows are,
  so $(\pi,u,Q\text{ reduced})\leftrightarrow S$ is a bijection. ✓
- Fixedness: from $\mathrm{row}_{\sigma i}=d_i\,(\text{permuted, } D\text{-signed row}_i)$ I derived
  $u_{\sigma i}=d_iu_i\bar d_B$ with $\bar d_B=d_{r_B}u_{\sigma r_B}$ constant on $B$, and then $S$ fixed
  ⇔ $Q_{\bar\sigma B,\bar\sigma C}=\bar d_B\bar d_CQ_{BC}$. ✓ Discrete term is $R(\sigma,d)$. ✓
- Unlabeled: $d\equiv+1$; a complementary pair exists iff some $u_i=-1$; with $u\equiv1$ compatibility is
  automatic; Burnside over the ordinary $S_n$ with $z_\lambda$. ✓
- Code read in full: `orbits`, `invariant_partitions`, `reduced` (with `v = d[r_B]*U[s[r_B]]` = $\bar d_B$
  and the constancy test), `count_fixed`, `count_unlabeled` implement exactly the text. `brute`
  enumerates fixed matrices via orbit signs and tests distinct-up-to-sign / no-opposite rows.
- Independent check (scratch, not bundled): networkx graph atlas (all graphs to 7 vertices), counting
  isomorphism classes with no complementary pair: 1,1,1,3,7,24,108,788 for n=0..7 — matches.
The complexity remark $2^{O(n\log n)}$ is plausible (≤ $2^np(n)$ signed types, each ≤ $B_n2^n$
partitions × signs) and is not part of the counted claim; read for coherence only.

## 3. Edge cases and hypotheses

$n=0$: $a_0=1$ (empty graph); $n=2$: the edge is excluded, the empty graph allowed (equal neighbourhoods
allowed) — matches He. Diagonal convention $S_{ii}=+1$ correctly encodes $i\notin N(i)$.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Gessel interview, ECA 2022 #S3I8 p. 3 | question, labeled EGF | PDF opened and read |
| Gessel, slides "Counting neighborhood-restricted graphs" (Brandeis, 19 Nov 2019) (added) | labeled values to n=7; unlabeled count stated as open | read through a mirror (sambuz.com transcription); MSU PDF link returned HTML |
| Gessel–Li, arXiv:0705.0042 (added) | analogy (point-determining reduction) | metadata only |
| Z. He, Zenodo 24859268 (added) | same question | PDF opened and read in full (6 pp.) |

## 5. Prior work

arXiv API: `abs:"complementary neighborhoods"` (2, unrelated ML), `abs:"complementary neighbourhoods"` (0),
`abs:"point-determining" AND abs:unlabeled` (3: list colourings, Gainer-Dewar's thesis 1312.0542 —
full text grepped, no complementary-neighbourhood count), `abs:antitwin` (unrelated), `abs:Gessel AND
abs:interview` (0). OEIS: `1,1,3,7,24,108,788`, `3,7,24,108,788`, `1,5,33,629,21937`,
`1,3,7,24,108,788,9930` — no results (API sanity-checked on A000088). Zenodo API:
`"complementary open neighborhoods"` (1: He 24859268), `"complementary neighborhoods" unlabeled`
(noise), `Gessel interview Mansour question unlabeled` (noise), `"ECA2022_S3I8"` (0). Web search
"Gessel graphs no two vertices have complementary neighborhoods unlabeled": Gessel's 2019 slides
(unlabeled count an open question), nothing else.

**He, Zenodo 24859268** (created 2026-12-05 10:13:56 UTC — in the window 2 Dec – 10 Dec 07:26 UTC):
same question, same conventions (full-set complement, equal neighbourhoods and disconnected graphs
allowed), Theorem 3: $u_n=\sum_\lambda z_\lambda^{-1}\sum_{\rho\in\mathcal P_{\pi_\lambda}}\mu(\hat0,\rho)W(\rho)$
with signed partitions, Möbius coefficients and closed weights $W=2^{b}$ under block-cycle parity tests;
values to $n=6$ equal to the entry's. Only in He: the closed weight formula (no recursion on smaller
reduced matrices), the explicit bit-complexity proof. Only in the entry: the subtraction recursion over
reduced sign matrices keyed by signed cycle type, and the values $a_7..a_{10}$. The two formulas are
equivalent reorganisations of the same Burnside count. Classification: PARALLEL-WORK. No pre-December
work counts the unlabeled class.

## 6. Reproducibility

`python3 checks/replay_gessel_noncomplementary.py` from a temp dir (absolute path), clean worktree:
exit 0, 32.7 s, prints the values above and `297 signed brute-force controls passed` (baseline 118.8 s,
same last line). The recursion is the proof's content; the computation is a check of it and produces the
listed values (SANITY-ONLY for the theorem). Added a Reproducibility section with command, options,
expected output.

## 7. Changes made

- 8dbee39 [Wave 10.1] State the theorem and values, credit He's Zenodo note answering the same question

## 8. Open gaps and coordinator requests

No gap. The candidate overlap Zenodo 24859268 is **confirmed** (same theorem, created 5 Dec 2026 10:13
UTC): please add the "Independent overlapping work" notice with `review/tools/overlap_notices.py`.
Requests:
- `catalog.tsv` credit column: "Labeled EGF G(½log(2e^x−1)): Gessel (ECA 2022 interview; 2019 slides). The same question is answered by an exact Burnside formula over signed partitions in Z. He, Zenodo 10.5281/zenodo.24859268 (created 5 Dec 2026, 10:13 UTC), values to n=6. Only here: the recursive route and values n=7..10."
- `catalog.tsv` scope / `RANKING.md` blurb: "Gessel's question (3): exact Burnside formula, via a signed-partition recursion, for unlabeled graphs with no complementary open neighbourhoods; values 1,1,1,3,7,24,108,788,9930,237561,10954051 (same question answered in He's Zenodo note of 5 Dec 2026)."
- Rank 177: the headline is shared with a parallel note and the result is a computable formula rather than a closed form; leave or move slightly down.
- The sequences (labeled and unlabeled) are not in OEIS; the owner may wish to submit them.
