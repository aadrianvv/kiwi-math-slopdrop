---
id: Wave 55.6
rank: 14
path: results/number-theory-and-additive/wave-55-6-arbitrary-sumset-intersection-spectra-in-z/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NEW-EXTENSION — van Doorn–Monticone–Tang (arXiv:2604.18869) Thm 1.1 realizes every X∋1 in X-dependent semigroups; here in Z
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The cancellation-packet plus mixed-radix construction correctly realizes every X ⊆ N with 1 ∈ X as a sumset-intersection spectrum of a strictly decreasing sequence in Z; source numbering resolved to arXiv v3 Problem 3 (journal number unverifiable), credits sharpened.
---

## 1. Statement reviewed

For every $X\subseteq\mathbb N=\{1,2,\dots\}$ with $1\in X$ there are sets $A_1\supsetneq A_2\supsetneq\dots$ of integers with $A=\bigcap_qA_q\neq\emptyset$ such that, for every $k\in\mathbb N$, $kA=\bigcap_qkA_q$ holds iff $k\in X$. ($1\in X$ is necessary since $1A=A=\bigcap_qA_q$.) This answers "What sets of integers arise in this way?" of Nathanson's Problem 3 (arXiv:2512.23574v3 §4) with the ambient semigroup fixed to $(\mathbb Z,+)$, for every $X$ (finite or infinite complement, including $X=\mathbb N$ and $X=\{1\}$).

## 2. Proof read

- Fact 1 ($x_h=h+1\notin hD_h$, $D_h=\{0,1\}\cup[h+2,3h+3]$): any summand $\ge h+2$ overshoots; otherwise sum $\le h$. OK.
- Fact 2 ($x_h+D_h\subseteq(h+1)D_h$): $d=0$: $(h+1)\cdot1$; $d=1$: $(h+2)+h\cdot0$; $d\in[h+2,3h+3]$: $x_h+d\in[2h+3,4h+4]$, either $\le3h+3$ (one element, $h$ zeros) or in $[3h+4,4h+4]\subseteq[2h+4,6h+6]$ (two elements, $h-1$ zeros). OK.
- Fact 3 ($2x_h,3x_h\in D_h$; $tx_h$ a sum of $\le t/2$ elements for $t\ge2$). OK.
- Coordinates, packets, $\mathcal B_q$, $\mathcal D$: well defined; escape coordinates unique to $(h,j)$, so no cross-component cancellation. Coefficient bounds: baseline $\le3h+3$, escape $\pm1$, neutral $1$. Added: $C_i=1$ on unused indices so $L_i$ is defined for all $i$.
- Digit fact 1: if $|u_i|,|v_i|\le kC_i$, $\Phi(u)=\Phi(v)$, last difference at $i\ge k$: $L_i>2k\sum_{a<i}C_aL_a$ since $L_i=1+2i\sum_{a<i}C_aL_a$. OK. Digit fact 2: $|y|\ge L_i-k\sum_{a<i}C_aL_a>L_i/2$ for last index $i\ge k$, so support bounded. OK.
- Strict decrease (neutral unit of label $q$, injectivity on $\mathcal B_1$) and $\bigcap A_q=\Phi(\mathcal D)\ni0$ (preimages coincide by injectivity; no label is $\ge q$ for all $q$). OK.
- $k\in X$: for $q$ beyond the digit-fact-2 bound for $(y,k)$, all escape and neutral coordinates of the lifted sum vanish; packet multiplicities equal (spelled out in the file: escape coefficient $m_i-m_h$); coefficient at $b_h$ lies in $tx_h+(k-th)D_h$; cases $t=0,1,\ge2$ use facts 2–3 and $k\ne h$ (for $t=1$, $k>h$ so a baseline entry exists). Reconstruction coordinatewise in $\mathcal D$ (finitely many nonzero components). OK.
- $k\notin X$, $h=k\ge2$: full packet of any label $\ge q$ gives $x_hL_{b_h}\in hA_q$; if in $hA$, digit fact 1 at $k=h$ with $b_h\ge h$ forces coefficient $x_h\in hD_h$, contradicting fact 1. OK.
- $E=\emptyset$: only neutral coordinates, $\mathcal D=\{0\}$, spectrum $\mathbb N$. Noted in the file.

## 3. Edge cases and hypotheses

$X=\mathbb N$, $X=\{1\}$, $E$ infinite (infinitely many components, each vector nonzero in finitely many), $h=2$ (one escape coordinate per packet), packets of several labels in one component (handled by $t=\sum t_j$), repeated summands. The ambient structure is the group $\mathbb Z$ (Problem 3 says "additive abelian semigroup"; $\mathbb Z$ qualifies). The sequence is strictly (not just asymptotically strictly) decreasing.

## 4. Cited results

| Citation | What is used | How verified |
|---|---|---|
| Nathanson, arXiv:2512.23574v3 (= BAMS 114 (2026) 228–236), §4 Problem 3 | the problem | opened arXiv v3 PDF; Problem 3 quoted verbatim into the file. arXiv metadata carries the BAMS journal ref; Crossref gives 114(2), 228–236. The Cambridge version of record is paywalled: the earlier header claim "Problem 4.1 in the journal" could not be confirmed and was removed |
| Marques–Nathanson, arXiv:2603.14510, Thms 4–5, Cor. 2 | prior special spectra in Z (credit only) | opened and read |
| Nathanson, arXiv:2604.04781v2, Problems 4, 7, Thm 14 | context; the result answers the additive analogue of Problem 7 (and 4, $Q=\mathbb N$) for $S_0=\mathbb Z$ | opened and read |
| van Doorn–Monticone–Tang, arXiv:2604.18869v2, Thms 1.1–1.2, §3.1 | architecture (single exclusions + product) credited | opened and read; their $S_n$ is a concatenation semigroup with absorbing $\alpha,\beta$ |

## 5. Prior work

Queries: arXiv API (`all:"intersection" AND all:"sumset" AND all:"decreasing"`, `all:"sum intersection"`, `all:"product intersection"`, `abs:Nathanson AND abs:intersection`, `all:"intersections of sumsets"`); web search "sum intersection set integers Nathanson strictly decreasing every set containing 1 realized in Z"; web search for the journal "Problem 4.1"; OpenAlex citing lists of the source and of arXiv:2604.04781 / 2604.18869. Also read Nathanson's survey arXiv:2603.15556 §9.

Closest: VDMT Theorem 1.1 proves the same classification over all semigroups using X-dependent, non-commutative semigroups; Marques–Nathanson realize $\{1\}\cup[h_0,\infty)$ and $\{h:d\nmid h\}$ in Z. No realization of arbitrary spectra in Z found. Classification NEW-EXTENSION (extends VDMT Thm 1.1 to the fixed group Z; architecture credited). Public AI-proof repositories on github.com were not searched in this review.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave55_6Closure.lean` exposes `wave55_6_ranked_closure` with the complete positive-order spectrum quantifiers and actual repeated-summand `sumset` semantics. `formalization/replays/check-wave55-6.sh` rebuilds both local modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 8 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE55-6-SCOPE.md`.

Proof is pure. Bundled `checks/sumset-intersection-spectra-replay.py` is SANITY-ONLY (bounded checks of facts 1–3 for $h\le33$, packet multiplicities, sample digit inequalities); it does not check the theorem itself and nothing in the proof depends on it. Ran from clean worktree: `python3 checks/sumset-intersection-spectra-replay.py` → `Passed 1344 collapsed-order checks, 1360 packet multiplicity checks, and all test digit inequalities.` (11 s wall on a loaded machine, 4.7 s CPU). Replay section added to the proof file. Facts 1–3 and the digit inequalities were also verified by hand for all $h$ (§2), which is what the proof needs.

## 7. Changes made

- 60554f4 [Wave 55.6] Add setup, quote Problem 3, and spell out the packet count (also replaced the unverified "Problem 4.1 in the journal" by the BAMS reference in the theorem paragraph)
- c2a7a2c [Wave 55.6] Resolve source numbering and credit prior realizations precisely
- (this report) [Wave 55.6] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps. The journal (BAMS) problem number remains unverified (paywall); arXiv v3 Problem 3 is the verified locator. Requested `catalog.tsv` edits for `Wave 55.6`:
- `source` → "Nathanson (2025/2026), arXiv:2512.23574v3 §4 Problem 3 = Bull. Aust. Math. Soc. 114 (2026) 228–236"
- `scope_summary` → "Nathanson Problem 3 (arXiv v3 §4): every set X ⊆ N with 1 ∈ X is the sumset-intersection spectrum of a strictly decreasing sequence of sets of integers, via cancellation packets and positional coding."
- `credit_and_scope_notes` → "Over X-dependent (non-commutative) semigroups every X ∋ 1 was realized by van Doorn–Monticone–Tang (arXiv:2604.18869, Thm 1.1), whose single-exclusion-plus-product architecture is reused; Marques–Nathanson (arXiv:2603.14510) realized special spectra in Z. Retained contribution: realization of every X ∋ 1 in the fixed group Z. Journal problem number not verified (paywall)."
The current catalog text "Nathanson journal Problem 4.1" should be removed (unverified).

**Pre-merge source follow-up.** The [journal version](https://doi.org/10.1017/S0004972726101270) confirms §4, Problem 4.1. The same question is [Problem 3 in arXiv v3 §4](https://arxiv.org/html/2512.23574v3#S4). This supersedes the earlier uncertainty about the journal number, without changing scope or the prior-work verdict.
