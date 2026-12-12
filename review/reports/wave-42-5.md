---
id: Wave 42.5
rank: 129
path: results/enumerative-combinatorics/wave-42-5-four-permutation-avoiding-words/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 429605 (2022, unanswered) gives the construction and exponential order; construction is the Zimin word
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The exact value μ(n,4)=2^{n−2}+1 (n≥2) via pairwise-intersecting letter intervals, 1-D Helly and an overlapping split, and the midpoint rigidity of optimal words, are correct; the bundled exhaustive search confirms n≤7; edits add the MO definitions, Zimin-word credit and a replay section.
---

## 1. Statement reviewed

For the MO 429605 notion (project to $S$, contract runs; $k$-avoiding if no $w_S$, $|S|=k$, has a
factor of $k$ distinct letters; $\mu(n,k)$ = min length of a $k$-avoiding word using all $n$
letters): $\mu(n,4)=2^{n-2}+1$ for $n\ge2$, $\mu(1,4)=1$; every optimal word for $n\ge4$ has a
unique common point of the interior-letter intervals, at its midpoint, and both overlapping
halves are optimal. Companion: an upper bound $O_k(2^{n/(k-3)})$ for fixed $k\ge4$.

Source (opened via the Stack Exchange API; Bogdan, 2022-09-01, 0 answers, 2 comments): asks for
"the asymptotics of $\mu(n,k)$", states $\mu(n,4)$ "is exponential in $n$" with an upper-bound
construction and an unspecified lower bound, and superpolynomial growth for fixed $k$ (comment:
$\Omega(n^p)$ for every $p$). The entry settles the $k=4$ case exactly; the general-$k$ asymptotics
(the main question) remain open, as header and catalog say. Scope line accurate.

## 2. Correctness

Read in full: factor inheritance of avoidance; ends occur once in a shortest word (deleting an
end letter that recurs keeps all letters and avoidance); disjoint $I_x,I_y$ give $axyb$ in
$w_{\{a,b,x,y\}}$; 1-D Helly gives $p$; $p<$ last position (since every $I_x$ ends before $b$),
so the prefix has exactly $n-1$ letters, likewise the suffix; recurrence
$\mu(n,4)\ge2\mu(n-1,4)-1$ from $\mu(3,4)=3$ gives $2^{n-2}+1$. Rigidity: the common set is an
interval; two common points would give a disjoint split and $2\mu(n-1,4)$; equality forces both
halves to length $\mu(n-1,4)$, i.e. $p$ is the midpoint. Construction: $x_i$ at odd multiples of
$2^{i-1}$, so the least selected letter separates all others after contraction; the three
endpoint cases checked. Companion bound read for coherence (case split on $e\in\{0,1,2\}$
nontrivial blocks); verified numerically by the bundled script for $4\le k\le7$, $n\le11$.

## 3. Edge cases and hypotheses

$n=1$ (length 1), $n=2$ ($ab$), $n=3$ (every word is 4-avoiding; $\mu=3$) handled; the
recurrence is used for $n\ge4$. For $n\ge2$ the ends are distinct.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 429605 + comments | definitions, known facts, example word | opened (SE API) |
| Zimin word (added: Bean–Ehrenfeucht–McNulty 1979; Zimin 1982) | identification of $W_m$ | standard; not needed by the proof |

## 5. Prior work

Queries: web "\"permutation-avoiding\" word projection contracting runs minimum length exponential
2^{n-2}+1"; web "\"k-permutation-avoiding\" OR \"permutation-avoiding words\" minimum length
superpolynomial Zimin projection alphabet" (only Zimin-pattern avoidance literature: Carayol–
Göller 1902.05540, Cooper–Rorabaugh 1409.3080 — different problem); arXiv
`abs:"permutation-avoiding" AND abs:word` (14 hits, all classical pattern avoidance),
`abs:"permutation avoiding word"`, `abs:words AND abs:"consecutive duplicate"`, `abs:"every
projection" AND abs:word AND abs:permutation`, `abs:"Davenport-Schinzel" AND abs:permutation AND
abs:factor` (0 each); Zenodo `"permutation-avoiding"`, `"permutation avoiding word"`, `429605`
(0); MO linked/related questions (none relevant). NO-EARLIER-MATCH. The asker says a lower bound
was known to them ("a bit (but not too much) more involved") without giving it; the exact value
may be easy for them, which bears on rank rather than credit.

## 6. Reproducibility

`python3 …/checks/replay_four_permutation_avoiding.py` → exit 0, 0.63 s; output as recorded in the
file (exact minima 2, 3, 5, 9, 17, 33 for $n=2..7$). Code read: BFS state compression (longest
distinct suffix per 4-set) is exact for this avoidance notion; first-appearance symbol
normalization loses no word up to relabeling; the construction checks enumerate every
projection. SANITY-ONLY. Added the Reproducibility section.

## 7. Changes made

- 376d61d [Wave 42.5] Quote the MO definitions and question; add prior-work and replay sections
- (date fix folded into the report commit) correct the MO post date to 2022-09-01

## 8. Open gaps and coordinator requests

None. Catalog scope/credit accurate; optionally add to the credit column "Construction = Zimin
word; exponential order and construction from the MO post." Rank 129 is reasonable.
