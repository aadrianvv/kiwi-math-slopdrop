---
id: Wave 46.5
rank: 129
path: partials/wave-46-5-grid-no-equal-diagonals/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 491045 (2025, unanswered): Ω(√n), 3n/4+7; asker's 2026 comment: 2n/3+o(n) via Joos–Mubayi (stronger 3-colour condition)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The explicit O(n^{3/4}) colouring of the n×n grid with no 2×2 subgrid having both diagonals monochromatic is correct (algebra rechecked; brute force confirms s=2,4 with exactly s^3 colours); edits quote the question and its 2026 comment and complete the credit for the linear bounds.
---

## 1. Statement reviewed

For every $n\ge2$ there is a colouring of $[n]\times[n]$ with $<8n^{3/4}$ colours such that for no
distinct rows $i,i'$ and distinct columns $j,j'$ are both $c(i,j)=c(i',j')$ and
$c(i,j')=c(i',j)$. Source MO 491045 (WRayn, 2025-04-14, 0 answers; opened via SE API) asks
for the least such $k$, gives $\Omega(\sqrt n)\le k\le 3n/4+7$; the asker's comment of
2026-05-19 adds $k\le2n/3+o(n)$ via Joos–Mubayi. The entry gives an upper bound only — a
partial answer, as header and catalog say ("Partial Theorem"). The file said "the post's upper
bound was linear"; still true, now with the 2026 comment recorded.

## 2. Correctness

Read in full and recomputed: sum of the four $t$ values $=(a+a')(x+x')$ in characteristic 2;
case $a=a'$: column-only term $B(ax,y)$ cancels, remainder $B(\delta,y+y'+a(x+x'))=B(\delta,\delta)$;
case $x=x'$: row-only term $B(b,ax)$ cancels, remainder $B(\delta,y+y')=B(\delta,\delta)$ with
$\delta=y+y'\ne0$; $B(z,z)=N(z)$-type anisotropic form nonzero for $z\ne0$ iff $u^2+u+\gamma$
irreducible, existence of $\gamma$ since $v\mapsto v^2+v$ has image of size $s/2$. Colour count
$|K||L|=s^3$ for $s^4$ rows; padding $s^4<16n\Rightarrow s^3<8n^{3/4}$ (with $s\ge2$, fine for
$2\le n\le16$). Brute force (scratch, GF($2^m$) arithmetic, every row pair, matching
$(A,B)$ against $(B,A)$ across columns): $s=2$: $16\times16$, 8 colours, 0 bad; $s=4$:
$256\times256$, 64 colours, 0 bad (about 1 min).

## 3. Edge cases and hypotheses

Monochromatic $2\times2$ (both diagonals the same colour) is included and excluded by the same
argument. $n=1$ trivial. Only additivity of $B$ in the second argument is used, so the
non-symmetry of $B$ is harmless.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 491045 + comment | question, bounds | opened (SE API) |
| Joos–Mubayi arXiv:2208.12563 | context (2n/3+o(n), stronger condition) | abstract opened |
| Axenovich–Füredi–Mubayi, JCTB 79 (2000) 66–86 (added) | context (origin of the 3-colour question; 2n/3 lower bound) | cited in Joos–Mubayi abstract; lower-bound value as reported by a search summary, paper not opened |

## 5. Prior work

Queries: arXiv `abs:"alternating 4-cycle"` (Kamčev–Müyesser 2209.06807, different),
`abs:"generalized Ramsey" AND abs:"K_{n,n}"` (Bal–Bennett 2507.13329 on $C_{2k}$ with ≥3
colours; Lane–Morrison 2405.16653; Bal–Bennett–Heath–Zerbib 2405.15904; Joos–Mubayi; Xu–Zhang–
Jing–Ge 2004.01932 — all for "≥ q colours" conditions, linear for $C_4$),
`abs:"Erdős-Gyárfás" AND abs:bipartite` (Li–Broersma–Wang 2111.00879), `abs:"monochromatic
diagonals"`, `abs:"color patterns" AND abs:"generalized Ramsey"`, `abs:alternating AND
abs:"four-cycle" AND abs:coloring`, others (0 relevant); Zenodo `491045`, `"monochromatic
diagonals"`, `"both diagonals" AND grid AND colouring`, `intercalate AND colouring AND grid`
(0); web "colouring n×n grid no 2×2 subgrid both diagonals monochromatic minimum number of
colours sublinear" (rectangle-free grid colouring literature only) and an extended web search on
$abab$-free colourings of $K_{n,n}$ (nothing sublinear). NO-EARLIER-MATCH. Note: the stronger
condition (every $C_4$ ≥3 colours) is linear, so the gain comes entirely from allowing $aabb$
and $aabc$-type 4-cycles.

## 6. Reproducibility

Nothing bundled, nothing needed; the scratch brute force is recorded in the file as not
bundled.

## 7. Changes made

- c3202b3 [Wave 46.5] Quote the MO question and its 2026 comment; complete the prior-work credit

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column, suggested: "Credits MO 491045 (Ω(√n), 3n/4+7) and the asker's 2026 comment (2n/3+o(n) via Joos–Mubayi 2022); retained contribution is the first sublinear bound, O(n^{3/4}), by an anisotropic quadratic-extension colouring." Scope column accurate. Rank 129 is reasonable (a clean improvement from linear to $n^{3/4}$ on an unanswered MO question).
