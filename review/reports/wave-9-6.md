---
id: Wave 9.6
rank: 1550
path: results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Allen–Böttcher–Clemens–Hamann–Skokan–Taraz arXiv:2607.03243 (even case, Thm 9; lower bound §3; Problem 22 open)
replay: formalization/replays/check-wave9-6-cold.sh — strict 30-module cold replay, 55 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none (external: multicolour regularity lemma; Figaj–Łuczak Lemma 5 = Jenssen–Skokan Lemma A.1; source §3 construction)
summary: The reduced-graph matching theorem (eligible matching ≥ (1/3−o(1))r) and its regularity transfer check out line by line, so R_3^2(C_n)=(3/2+o(1))n for odd n follows with the source's lower bound; edits are statement, credit and a sanity check.
---

## 1. Statement reviewed

Source conventions (arXiv:2607.03243 v1, Defs. 6–7): a colour change is a
vertex incident with edges of two colours; $`R_q^k(G)`$ is the least $`N`$ such
that every $`q`$-colouring of $`K_N`$ has a copy of $`G`$ with $`\le k`$ colour
changes. Problem 22 (§6, verbatim): "Determine the behaviour of $`R_3^2(C_n)`$
for odd $`n`$." Claim: for every $`\xi>0`$ there is $`n_0`$ with
$`\lfloor(3n-4)/2\rfloor<R_3^2(C_n)\le(3/2+\xi)n`$ for all odd $`n\ge n_0`$. The
lower bound is the source's §3 construction ($`N=\lfloor(3n-4)/2\rfloor`$,
$`|W|=2`$ for odd $`n`$), which has no path $`P_n`$ with $`\le1`$ colour change; a
good $`C_n`$ would give one by deleting a cycle edge at a change vertex
(checked). The upper bound is new. Only the leading term is claimed.

## 2. Proof read

**§1 Eligibility.** Union of two intersecting connected bipartite graphs is
bipartite iff relative parities agree on shared vertices: OK. Closed odd walk
with $`\le2`$ changes in either case (u→v in one colour and back in the other
for a parity conflict; odd closed walk in the nonbipartite one plus an even
closed excursion in the other): OK. Even detours visiting any edge: OK.
Matching facts (near-perfect matchings in near-complete cliques/joins,
multipartite with no part above half, random-permutation transfer with
$`o(r)`$ loss, majority colour of a 2-coloured cut gives half): OK.
Sequential/compactness reformulation of the uniform statement: OK.

**§2 Near-spanning case.** Existence of a near-spanning component in a
2-coloured near-complete graph (split into two linear families, cross edges in
the other colour): OK. Fact 1 (component with a within-side edge and matching
$`h/4`$): uncovered vertices of a maximum matching of $`D`$ span no $`D`$-colour
edges, so they form an other-colour near-clique of size $`\ge h/2`$: OK. Fact 2
(eligible matching $`h/2`$), both subcases: OK. Main step: $`x\le1/6`$ ⇒
$`|U|/2\ge1/3`$ via fact 2 (eligibility is monotone when passing from the
restriction to $`U`$ to the full graph — checked); $`x>1/6`$ ⇒
$`x+(1-2x)/4=(1+2x)/4\ge1/3`$, the within-side edge certifying parity conflict
when $`C`$ is bipartite: OK. Sublinear $`U`$: OK.

**§3 Classification.** Weak limit $`\mu`$ of label triples on the compact
countable space; $`\Pr[\text{shared label index}>K]\le1/K`$ per colour (tail
sum of squared sizes); clopen passage to the limit; every pair of atoms
(including a self-pair) shares a finite label; no universal label in the
fragmented case. "Two triples sharing exactly one finite label" — rechecked the
argument that otherwise two coordinates are universal: OK. Case analysis
(opposite combinations $`(b,c')`$/$`(b',c)`$; both ⇒ four types with common
outside label $`a'`$ and inside types $`(b,c),(b',c')`$ = split; one ⇒ three main
labels, every triple has $`\ge2`$ of them = three-component case): OK. Forced
colours of cross edges from label disjointness: OK.

**§4 Split case.** All $`a_i\le1/3`$: score identity $`\sum(a_i+p)=3+2\cdot\tfrac12=4`$
recomputed; strictness argument; matching $`(1/3-a_i)+a_i`$ with enough room
($`a_j+a_k\ge1/3`$, $`a_i+a_j+a_k\ge2/3`$): OK. Largest part $`a\ge1/3`$: the
$`b_i>1/3`$ shortcut; bound $`\min\{a,(a+b_j+b_k)/2,p_{jk}+b_j+b_k\}`$ derived;
first two terms $`\ge1/3`$ since $`b_i\le1/3`$; sum of third terms $`2-a\ge1`$
(each matching edge counted in two pairs); single internal colour gives
$`\ge1/2`$: OK.

**§5 Three-component case.** Cut structure ($`X_i`$–$`X_j`$ in $`D_k`$, $`X_i`$–$`Z`$
in $`D_j\cup D_k`$); ineligible $`F_i`$ ⇒ bipartite with sides $`X_i`$ /
complement ⇒ internal $`X_i`$ edges in secondary colour-$`i`$ components and all
exterior edges in $`D_i`$: OK. Small parts: $`\sum u_i=z`$, $`\sum p_i=z`$,
exterior room $`1/3+a_i`$, ineligible case gives $`p=z/2`$ on the other two and
$`\min(u_j,u_k)<z/2`$: OK. Large part, eligible: $`a\le2/3`$ trivial; $`a>2/3`$
with $`x\ge a-2/3`$ gives $`1/3`$, else majority colour plus colour-$`i`$ clique
gives $`(a-x)/2>1/3`$: OK. Ineligible: $`a\ge2/3`$ trivial; $`s\ge d`$ gives
$`(a+d)/2=1/3`$; $`s\ge\min(a,1-a)/2\ge d`$ for $`a\ge4/9`$ (recomputed both
ranges); last case $`1/3\le a<4/9`$, $`s<d`$: $`a_j,a_k<d`$, $`z>0`$, cross matching
$`a-1/3\le a/2\le s`$, remaining exterior $`2d`$ with independent parts $`<d`$,
multipartite matching $`d`$, eligibility via $`D_i\cap D_j\supseteq Z`$:
total $`1/3`$. OK.

**§6 Transfer.** Multicolour regularity, majority colour $`\ge1/3`$ on regular
pairs, irregular pairs as missing edges ($`\le\delta r^2`$). Scaffold closed walk
of length $`O(r)`$ with one designated traversal per matching edge; reservoir of
$`\gamma m`$ per cluster; greedy embedding of the scaffold as a cycle
(candidate sets shrink by a factor $`\ge d-\epsilon`$ at most twice, stay
$`\gg\epsilon m`$; $`O(r)`$ used vertices negligible as $`m\to\infty`$ with $`r`$
bounded): OK (standard). Odd-path replacement: checked Jenssen–Skokan Lemma A.1
statement ((δ,d)-super-regular, equal sides $`m`$, every odd
$`3\le\ell\le2(1-5\delta)m`$); endpoints adjoined to pools keep
super-regularity; independent choices give every odd length from the scaffold
length $`L`$ up to $`L+2t(m'-1)`$; colour sequence (hence $`\le2`$ changes) and
parity preserved. Parameter order and $`2(1-O(\gamma))(1/3-\eta)(1-\epsilon)(3/2+\xi)n>n`$
recomputed: OK.

No mathematical repair was needed. The writeup is terse (many "standard" steps
compressed into a sentence) — that, not any identified error, is why
confidence is *medium*; a second reader should re-derive §§3 and 5 independently.

## 3. Edge cases and hypotheses

Small $`n`$: only asymptotic claim. Single-cluster intersection $`A\cap B=\{u\}`$:
handled by the nonbipartite-component branch (two distinct actual vertices of
cluster $`u`$ become the change vertices). Zero-size $`Z`$ in §5 and $`a=1/3`$
boundary: handled ("use $`D_i`$ alone"). Small reduced graphs: the bundled check
shows $`r\le4`$ can have no eligible subgraph at all (cliques of size $`\le2`$ are
bipartite), consistent with the $`o(r)`$ error and $`r\ge r_0`$.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Allen et al., arXiv:2607.03243 v1: Defs 6–7, §3 construction, Thm 9, Problem 22, §6 remarks | definitions, lower bound, problem | opened and read (HTML, full text) |
| Jenssen–Skokan, arXiv:1608.05705, Lemma A.1 (= Figaj–Łuczak arXiv:0709.0048, Lemma 5) | odd paths of all lengths in super-regular pairs | opened and read Lemma A.1 and Lemma 8.3 (PDF) |
| Multicolour Szemerédi regularity lemma | reduced graph | standard; not re-opened |
| Gyárfás–Király, arXiv:1604.02791 | (was cited for the label viewpoint) | abstract only; reattributed to Gyárfás's 1977 duality, which this abstract recalls |

## 5. Prior work

Queries: arXiv API `all:"colour changes" AND all:cycles`, `all:"few colour changes"`,
`abs:"colour changes" AND abs:Ramsey`, `abs:"odd cycles" AND abs:"colour changes"`,
`all:"color changes" AND all:Ramsey`, `all:"colour change" AND all:"odd cycle"`;
web search for the problem wording; Semantic Scholar citations of 2607.03243
(rate-limited, not obtained). Only the source paper (and an unrelated hypercube
paper, arXiv:2605.20184) surfaced. No resolution of Problem 22 found.
NO-EARLIER-MATCH. The method is the Łuczak connected-matching method adapted to
"eligible" two-colour unions; the matching theorem and its case analysis are new
as far as found.

## 6. Reproducibility

The proof relies on no computation. The prose mentions a "companion replay"
(label families 9/54/27, 700 DP checks, 1,800 colourings) that was never
bundled; it could not be rerun and is flagged in the file. Added
`checks/sanity_eligible_matching.py` (SANITY-ONLY, standard library) and
`checks/REPLAY.md`. Command:
`python3 results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/checks/sanity_eligible_matching.py`
— PASS in about 27–32 s, output identical to REPLAY.md on two runs. Content:
blossom vs brute force (700 graphs); source template blown up with parts $`q`$
has largest eligible matching exactly $`q=r/3`$ for $`q=3,\dots,7`$ (sharpness of 1/3);
exhaustive $`r\le5`$; 20000 random template blow-ups (parts 3..8, $`p\le5`$):
worst $`r/3-1/3`$; a simulated-annealing search over unstructured colourings is
weak (does not rediscover the template) and is reported as such.

## 7. Changes made

- `2a9d75c` [Wave 9.6] Add SANITY-ONLY eligible-matching replay
- `2cc1183` [Wave 9.6] Add exact statement, fix credits and add prior-work section
- (this report) [Wave 9.6] Add first-read review report

## 8. Open gaps and coordinator requests

No gaps found. Recommend an independent second read of §§3–5 (dense case
analysis). Status ⬜→⚙️. Requested shared-file updates:
- `catalog.tsv` row Wave 9.6: `status` `⚙️`, `has_checks` `⚙️`; in
  `credit_and_scope_notes` replace "Earlier small-case checks mentioned in prose were previously run and are not bundled as executables." by
  "Small-case checks mentioned in the original prose were never bundled and are unverified; an independent SANITY-ONLY check was added in the 2026-12 campaign."
- README / RANKING rows showing the status icon for Wave 9.6: ⬜ → ⚙️.

## Ranked-closure campaign audit (2026-12-25)

Added `wave9_6_ranked_closure`, packaging the explicit eventual lower/upper bounds for every `ξ>0` and the ratio limit `3/2` for the actual natural-infimum forcing order. `ForcesCycle` quantifies over every symmetric three-colouring of the complete graph and requires a simple cycle with at most two cyclic colour changes. The lower colouring, eligible matchings, simultaneous regularity, reduced walks, and embedding are local Lean proofs using mathlib's regularity infrastructure, not unstated external premises.

All modules compiled with allowed axioms on the first cold run, but the placeholder scanner falsely flagged “admit” in an ordinary doc-comment sentence. After fixing the scanner to strip nested Lean comments, the complete strict 30-module replay was rerun and exited zero with 55 reports using only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE9-6-SCOPE.md`.
