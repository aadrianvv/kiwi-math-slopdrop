---
id: Wave 53.8
rank: 191
path: results/posets-and-topology/wave-53-8-schur-positive-interval-posets/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — source Le Mogne–Pons arXiv:2604.00245 Problem 2; no later work found
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The elementary classification (a graded finite set has an order with symmetric interval polynomial iff the grades are gap-free; the statistic-only tree order gives the sum of m_j s_(j)) and the lift criterion are correct; the order satisfies only the literal wording of Problem 2 and not the authors' stated aim (equality with A_lambda(q,t,1)), which now says so in the file.
---

## 1. Statement reviewed

(a) For a finite set $X$ with $\sigma:X\to\mathbb Z_{\ge0}$, $m_j=|\sigma^{-1}(j)|$: some partial order makes $B(q,t)=\sum_{x\preceq y}q^{d(x,y)}t^{\sigma(y)}$ symmetric iff $m_j>0$ for $0\le j\le M=\max\sigma$; then a rooted tree order gives $B=\sum_j m_j s_{(j)}(q,t)$. (b) Applied to triangular Dyck paths with $\sigma=\mathrm{sim}_\theta$ for a sim-sym tableau: Problem 2's polynomial is symmetric and Schur positive. (c) That $B$ has a Schur-positive lift $A(q,t,r)$, $A(q,t,1)=B$, iff $m_0\ge m_1\ge\dots$.

Source: Le Mogne–Pons, arXiv:2604.00245v1 (31 Mar 2026; only version), §5.2 Problem 2 (opened, PDF p. 26): "Find a partial order ⪯ on the triangular Dyck paths of λ such that the polynomial (32) … is symmetric and Schur positive", immediately followed by "Note that what we actually want is for the polynomial to be equal to some Schur positive function $A_\lambda$ expanded in $(q,t,1)$." The entry answers the literal wording with an order that ignores the paths' structure (one chain through one representative per grade, everything else hung from it). It states that it "does not model the actual Tamari order" and does not settle the three-variable request. I added a scope note: for $\lambda=(2,1)$, $A_{(2,1)}=s_3+s_{11}$ (paper eq. (31)), and the area counts $(1,2,1,1)$ are not monotone, so the tree polynomial has no Schur-positive lift and cannot equal $A_\lambda(q,t,1)$ under either reading of the note. The value of the result is therefore mainly negative and clarifying: the literal two-variable requirement is too weak to force any structure.

## 2. Correctness

Read in full. Necessity: diagonal intervals give coefficient $m_j$ of $q^0t^j$; symmetry gives an interval of distance $M$ ending at a $\sigma=0$ vertex; suffixes of a longest chain are longest between their endpoints, giving $q^jt^0$ for all $j\le M$. Correct. Sufficiency: in the tree order the interval $[x,y]$ is a chain, $d=\sigma(x)-\sigma(y)$, so each $x$ of grade $j$ contributes $\sum_{b\le j}q^{j-b}t^b=s_{(j)}(q,t)$. Correct. (b): sim-sym means $A_\theta(q,t)=A_\lambda(q,t)$ (Def. 3.8), a symmetric polynomial, so sim and area are equidistributed; areas $|\lambda|-|\mu|$ take all values in $[0,|\lambda|]$ along a corner-deletion chain. Correct. (c): branching rule; for $\ell(\lambda)\in\{2,3\}$ the shape $(\lambda_1,\lambda_2)$ interlaces and contributes a two-row term with coefficient 1, which cannot cancel; so only rows occur and $c_i=m_i-m_{i+1}$. Correct. Example: $m_0=1$ (only $\mu=\lambda$), $m_1$ = number of removable corners. Correct.

## 3. Edge cases and hypotheses

$X=\varnothing$ handled; $M=0$ (antichain) gives $B=m_0$. The interval statistic uses $\sigma$ of the top element, as in Problem 2.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Le Mogne–Pons, arXiv:2604.00245v1 | Problem 2, definitions of area and sim-sym, symmetry of $A_\lambda(q,t)$, eq. (31) | opened, §§2.3, 3.3, 5.1–5.2 read |
| Branching rule for Schur polynomials | part (c) | standard (Macdonald I.5); not opened |

## 5. Prior work

Queries: arXiv `abs:"triangular partitions"`, `abs:"sim-sym"`, `abs:"triangular Dyck paths"` (newest first; only the source and earlier Bergeron–Mazin-type papers, none on Problem 2); Zenodo `"sim-sym"`, `2604.00245`, `"triangular partitions"`, `"triangular Dyck paths"`, `"interval enumeration" AND "Schur positive"` (0 hits each). Classification NO-EARLIER-MATCH; the content is elementary.

## 6. Reproducibility

Pure proof; nothing bundled or needed.

## 7. Changes made

- f56d45e [Wave 53.8] State that the order is a statistic-only tree; add prior-work section

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` scope column: "arXiv 2604.00245 Problem 2, literal two-variable clause: a tree order built from the sim statistic alone (unrelated to the paths' structure) makes the interval polynomial symmetric and Schur positive; the authors' stated aim (equality with A_lambda(q,t,1)) is not met by it, and fails already at lambda=(2,1); not settled."
- `RANKING.md` blurb accordingly. Rank 191 is, if anything, high for a degenerate solution of a literal wording; consider moving it down.
