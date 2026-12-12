---
id: P3e
rank: 124
path: projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-loopless-88-and-eight-cycles.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — no work on eventual constants for (a,a,−b,−b) found; Rué 2013 (positive repeated lists) does not apply; parity step classical
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: quartic-loopless-structural-proof.md (same group: 4 | c, inequality c ≥ 4h+8l, c ≥ 80, fixed-step progressions at c = 80, 84)
summary: Under the loopless hypothesis (automatic for (2,2,−3,−3)) the anchored inequality, the exclusion of c = 80, 84 (so c ≥ 88) and the eight-edge exclusion for c ≤ 92 were checked step by step and the eight-cycle classification by computer; statement, scope (existence, 88 and 92 open) and credit were added.
---

## 1. Statement reviewed

The group consists of `mixed-sign-quartic-loopless-88-and-eight-cycles.md` and `quartic-loopless-structural-proof.md` (README register row "Lower bound 88 in the loopless quartic progression and exclusion of eight-edge residual graphs when $`c\le92`$").

$`a,b`$ coprime positive integers; $`A\subseteq\mathbb Z_{>0}`$ infinite; $`R(n)`$ = number of ordered $`(x_1,x_2,y_1,y_2)\in A^4`$ with $`ax_1+ax_2-by_1-by_2=n`$; assume $`R(n)=c`$ (finite, positive) for all large $`n`$, and the loopless hypothesis ($`a`$ even, or $`a`$ odd and $`A`$ omits a class mod $`a`$). Then (1) $`4\mid c`$ and $`c\ge88`$; (2) if $`c\le92`$, every high loopless residual graph is empty, a four-cycle or a six-cycle, and $`B(M)\le4`$. For $`(2,2,-3,-3)`$ the hypothesis is automatic. Nothing is claimed about existence, and $`88,92`$ are not excluded. These are partial necessary conditions on the open case of Sárközy–Sós Problem 7.1 left by P3c (the family $`(a,a,-b,-b)`$, $`a\ge2`$). The README, CORRECTIONS and RANKING wording already say this accurately. I added a Statement section with all quantifiers to the 88 note.

## 2. Correctness

**Read in full (where errors were likeliest):**
- *Preliminaries (structural note).* The pairing $`R(n)=\sum_tg(t)g(n-t)`$ gives $`2\mid c`$, then $`g(t)`$ even for high $`t`$, then $`4\mid c`$ (off-diagonal pairs have a high, even factor). $`B(M)\le c`$ for large $`M`$, via $`(y,z,\min A,\min A)`$. Degree of $`y`$ is $`g(k+by)`$. "At least three labels" holds because two labels make the finite vertex set invariant under two reflections, hence under a nonzero translation. OK.
- *Loopless progression.* For even $`a`$ with odd $`k`$, $`b`$ is odd and $`y,z`$ have opposite parity. For odd $`a`$, a self-pair would lie in the omitted class. The graph is bipartite with even degrees, so the number of edges is even, $`4\mid h`$, and a nonempty graph has $`h\ge8`$. OK.
- *Anchored inequality* $`c\ge4h(k)+8l(k)`$. I re-derived the residual identity for the second-witness edges $`(v_y,M_x-y)`$ labelled $`u_y`$. I checked that the gap forces $`v_y>y`$, $`u_y>u`$ and all labels $`\ge u`$; that new ordered edges have sum $`>M_x`$, hence are new; the swap argument for one more edge; rounding $`2B+1`$ up to $`2B+4`$ (using $`B`$ even and $`4\mid h`$); the target $`au+k`$ independent of $`x`$; disjointness across labels; and $`\sum_xB(M_x)=h(k)`$. Gaps exist arbitrarily far out because $`|A\cap[1,X]|=O(\sqrt X)`$. OK.
- *Fixed-step progressions at $`c=80,84`$.* This section needs no gap: anchored graphs are only used as nonempty ($`h\ge8`$) or forced to $`h=12`$, and disjointness comes from labels being large. Each double-sum anchor contains the two old edges; when it is a four-cycle, the labels $`u\pm\delta_i`$ follow. Components of the step graph are bounded. In the two-family count at $`a(X_0+Y_2)-bM_0`$ I recomputed the intersection $`12+2(2w_1+w_2)`$ and the four-cycle constraint ($`w_1=4\Rightarrow w_2=2`$, $`w_2=4\Rightarrow w_1=0`$), so only $`(4,2)`$ survives, with union $`\ge80`$. I also checked $`T_p(X_i)=T_q(X_i)=X_{i+1}`$ from the degrees of $`q,q+d`$ in the square at $`X_0`$. OK.
- *88 note, exclusion of 80/84.* I checked the cyclic sums $`0,d,d+e,e+f,d+f,d`$ and the deduction $`e=f`$ (the alternatives give $`d=f`$ or $`e=d`$). I also checked $`p+d+e\notin A`$ (a third edge with one sum), $`T_p(X_2)=T_q(X_2)=X_2+\eta`$ from the degrees of $`q+d,p+d`$, $`X_2+2\eta\in A`$ (square at $`X_2`$) and $`p+2d+e\notin A`$ ($`q`$ already has degree two in the square at $`X_0`$). The two extra tuples are at the target, avoid the six designated coordinates (with $`W\ne Y_1,Y_2`$ by the forbidden values) and give $`2\times4=8`$ distinct ordered tuples. Total $`\ge88`$. OK.
- *Eight-edge exclusion.* $`h\le16`$ and $`B\le6`$. At $`h=16`$: three labels, 2-regular, multiplicities $`3,3,2`$. Two squares are impossible (each repeats the mean of its other two sums). I checked the word classification, the alternating identity and the walk table by computer (section 6). Every cross pair with an allowed sum is an edge, because the label is determined by the sum and lies in $`A`$. The double anchor works as follows. Both anchored graphs have $`h=16`$ and least label $`u`$ on three edges, which excludes the reflected shape. The steps are $`2e`$ and $`e`$, and the pair $`(p_0+2e,q_0+4e)`$ yields a fourth label $`u+2be/a`$ at the large anchor. OK. The claim $`a\mid e`$ follows because same-side vertices in a connected component are congruent mod $`a`$ (two neighbours of a common vertex differ by $`a(x-x')/b`$), as the note says.

**Read for coherence only:** the $`c\le76`$ four-cycle argument (I checked the label sequence and the $`T_p,T_q`$ contradiction) and the $`96`$-tuple grid count in the structural note. I followed the construction of the nine negative pairs, the two matchings and the $`3\cdot2\cdot4`$ extra tuples, but did not re-verify every distinctness clause.

No errors found; no edits to the mathematics.

## 3. Edge cases and hypotheses

- The loopless hypothesis is used essentially (bipartiteness, even edge counts). For odd $`a`$ with $`A`$ meeting all classes mod $`a`$ nothing is proved. The statement now says so.
- $`a=b=1`$ is zero-total and excluded by admissibility.
- "High" thresholds: every inequality is applied at sufficiently large residuals or post-gap anchors, which exist arbitrarily far out.
- The local six-cycle example (offsets $`0,d,e`$ / $`0,e,d`$) shows that the $`c=80,84`$ exclusion genuinely needs the global progression argument.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Sárközy–Sós 1997, Problem 7.1 | question | link as in P3a/P3b, not re-opened |
| Rué 2013, Thm 1 (arXiv 1104.2716) | distinction (credit added): positive lists only | PDF opened; hypotheses $`0<k_1<\dots<k_r`$ checked |
| Rué–Spiegel 2020 §1; Dirac 1951 | parity argument (credit) | Rué–Spiegel opened in P3a review; Dirac via DOI only |
| structural note (same group) | 4 \| c, (1), $`c\ge80`$, progressions | read as above |

## 5. Prior work

Queries: the arXiv, Zenodo and author-listing searches recorded in the P3d report (same date, newest first; no Oct–Dec 2026 item on linear-form representation constants), plus web search for `"2x_1+2x_2-3y_1-3y_2" OR "(2,2,-3,-3)" representation function constant`. That search returned only the general literature (Rué–Spiegel, Rué, Li–Ma, Kiss–Sándor, Nathanson). GitHub was not reachable from this environment. I checked Rué 2013 in particular, since repeated multiplicities with a common factor is exactly his hypothesis. His Carlson-theorem proof needs positive coefficients and does not decide $`(2,2,-3,-3)`$. Classification **NO-EARLIER-MATCH**. The parity step is classical; the residual-graph analysis and the bounds are specific to these notes. A negative search is not a priority certificate.

## 6. Reproducibility

The proofs use no computation and no script was bundled for this group. Added `checks/p3e_eight_cycle_check.py` (SANITY-ONLY, stdlib) and `checks/REPLAY-P3e.md`. Ran `python3 checks/p3e_eight_cycle_check.py` → `ALL PASS`, exit 0, 0.4 s, stdout sha256 `85e38e1b…`. It confirms the four cyclic words and their $`\Delta`$, the walk table (8 and 10 pairs), and that brute force with coordinates up to 14 finds exactly the two stated shapes. The root scripts do not concern P3e.

## 7. Changes made

- `ce18429` [P3e] Add sanity replay for the eight-cycle classification
- `4500500` [P3e] Add statement, scope and prior-work credit to the quartic notes
- (this report) [P3e] Add review report

## 8. Open gaps and coordinator requests

No open gaps. Cross-entry: P3c's use of the structural note (parity, $`4\mid c`$) is covered by this review. Shared files: no change needed. The README row, CORRECTIONS item 3 and RANKING blurb ("Lower bound and eight-edge exclusion under the stated loopless residual hypotheses; no existence result for the benchmark") are accurate. Optionally add to the project README line 4: "Campaign checks: `checks/REPLAY-P3d.md`, `checks/REPLAY-P3e.md`." Rank 124 looks reasonable for a partial necessary-condition result on an open case.
