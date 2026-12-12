---
id: Wave 47.6
rank: 155
path: partials/wave-47-6-caterpillar-deletion-crt/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — finite mean identity is Left to Solve PR 209032 (6 Dec 2026, credited, no asymptotics); CRT inputs Panagiotou–Stufler 2015, Stufler 2014
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The largest induced caterpillar M_n of a uniform unlabelled free tree satisfies M_n/√n ⇒ (2b/√μ)D_e and E C_n = n − κ√n + o(√n); the argument is correct, κ = (8b/3)√(π/(2μ)) ≈ 6.6431 is now explicit, and no earlier asymptotic result was found.
---

## 1. Statement reviewed

$`T_n`$ uniform unlabelled free tree on $`n`$ vertices; $`C_n`$ = minimum number of deleted
vertices leaving a (connected) caterpillar; $`M_n=n-C_n`$. With $`T`$ the rooted unlabelled
tree series, $`\rho`$ its radius, $`b=2+\sum_{j\ge2}T(\rho^j)`$,
$`\mu=1+\sum_{j\ge2}\rho^jT'(\rho^j)`$, and $`D_e`$ the diameter of the tree coded by the
standard excursion with $`d_e(s,t)=e(s)+e(t)-2\min e`$: $`M_n/\sqrt n\Rightarrow(2b/\sqrt\mu)D_e`$,
$`\mathbb E C_n=n-(2b/\sqrt\mu)\mathbb E D_e\sqrt n+o(\sqrt n)`$, also conditionally on
non-caterpillars.

Source: MO 432230 (11 Oct 2022, fetched via API; 0 answers; comments only clarify
unlabelled trees). The question asks for $`\mathbb E C_n`$ (and the non-caterpillar
conditional mean). The entry gives the first two asymptotic terms, not a formula: the
"Partial Theorem / asymptotic advance" label is accurate. I added the value
$`\mathbb E D_e=\tfrac23\sqrt{2\pi}`$, so the coefficient is a number
($`\kappa\approx6.6431`$), not just a symbol.

## 2. Correctness

Read in full and checked:
- **Path identity** $`M=\max_P|N[P]|=2+\max_P\sum_{v\in P}(\deg v-1)`$: correct, including
  one- and two-vertex cases; the bundled brute force confirms it for all 201 free trees with
  $`n\le10`$.
- **Boltzmann skeleton** (P–S §5, opened): blue vertices = fixed points, $`\xi`$ has pgf
  $`e^{z-1}`$ (Poisson(1)) since $`T(\rho)=1`$, independent of the cycle part; so
  $`\mathbb E D=\sum_{j\ge2}T(\rho^j)`$, $`\mathbb E\zeta=\sum_{j\ge2}\rho^jT'(\rho^j)`$. Mean mark along
  an ancestral line by many-to-one: $`\mathbb E\hat\xi+\mathbb ED=\mathbb E\xi^2+\mathbb ED=2+\mathbb ED=b`$. ✓
- **Concentration:** deviation $`n^{2/5}`$ over $`d\le n^{3/5}`$ i.i.d. terms with exponential
  moments gives $`\exp(-cn^{1/5})`$ ($`a^2/d\ge n^{1/5}`$); division by
  $`\mathbb P(|\Gamma|=n)=\Theta(n^{-3/2})`$ (P–S (5.4)); height tail from P–S Theorem 1.2
  ($`\exp(-cx^2/n)`$ at $`x=n^{3/5}`$). Path decomposition (lca, endpoint marks, excursions
  into decorations ≤ twice decoration size) checked. ✓
- **Scaling constant:** P–S (5.8): $`c_\Omega=\sqrt{1+\mathbb E\zeta}\,\sigma/2`$ with Le Gall's
  $`T_e`$ (coded by $`e`$), here $`\sigma=1`$; so $`\mathrm{diam}(A_n)/\sqrt n\Rightarrow2D_e/\sqrt\mu`$. ✓
- **Free trees:** Stufler Theorem 1.3 (opened) gives the TV coupling; gluing $`s`$ vertices
  changes $`M`$ by at most $`s`$ (checked). Second moment: Lemmas 9.6/9.7 (opened) give
  $`\mathbb P(H_n\ge x),\mathbb P(f_n\ge x)\le C n^{3/2}\gamma^x`$ and conditional uniformity of the
  fixed-point attachments (proof of Lemma 9.4); with $`\mathbb E M(A_k)^2\le Kk`$ (from the
  rooted good event and $`M\le k`$) this gives $`\mathbb EM_n^2=O(n)`$, hence uniform
  integrability. ✓
- **Non-caterpillar conditioning:** caterpillars ≤ $`2^{n-1}`$, free trees $`\asymp\rho^{-n}n^{-5/2}`$,
  $`2\rho<1`$. ✓
- **Recomputed:** $`\mathbb E D_e`$: Monte Carlo of 150 uniform labelled trees with $`n=20000`$
  (Prüfer) gives mean diameter$`/\sqrt n=3.3365`$ vs $`\tfrac43\sqrt{2\pi}=3.3422`$, confirming the
  normalization $`2D_e`$ = labelled-tree limit.
Read for coherence only: the class-V analogue of the second-moment bound (Stufler leaves
Lemma 9.5 "to the reader"; the entry likewise). No error found. Confidence medium only
because the free-tree second-moment step leans on a lemma whose V-case proof is sketched in
the source paper.

## 3. Edge cases and hypotheses

Unrestricted degrees ($`\Omega=\mathbb N`$, $`\Omega^*=\mathbb N`$) satisfy the P–S and Stufler
hypotheses. Root mark off by one handled. Class E is exponentially rare (Stufler Lemma 9.3).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 432230 | question | opened (API) |
| Left to Solve `mo-432230`, PR 209032 | prior finite identity (credited) | problem page opened: Lean statement `freeMean n positiveOnly = weightedMean n positiveOnly`, proof credited 2026-12-06, no asymptotics; GitHub PR not reachable from this environment |
| Panagiotou–Stufler, arXiv 1502.07180 | §5 sampler, (5.4), (5.8), Thm 1.1, 1.2 | opened, read |
| Stufler, arXiv 1412.6333 | Thm 1.3, Lemmas 9.3–9.7 | opened, read |
| Haas–Miermont, Ann. Probab. 2012 (added) | earlier proof of Pólya-tree CRT limit | not opened (credit only) |
| Wang, arXiv 1503.05014 (added); Szekeres 1983; Broutin–Flajolet | $`\mathbb E`$ diameter of CRT | Wang intro read (Szekeres law, Aldous identification); mean value from Broutin–Flajolet table via search, confirmed by my Monte Carlo |

## 5. Prior work

Queries: Zenodo `"432230"` (0), `caterpillar AND "free tree*"` (0),
`caterpillar AND unlabelled AND tree` (3, unrelated), `"caterpillar distance"` (0),
`caterpillar AND "continuum random tree"` (0), `caterpillar AND Pólya` (0),
`caterpillar AND mathoverflow` (0), `caterpillar AND random AND tree AND diameter` (1,
unrelated), `caterpillar AND "uniform random" AND tree` (0),
`"degree-weighted" AND path AND tree AND random` (0). arXiv: caterpillar with "random
tree(s)", unlabelled, Pólya, "largest caterpillar", "continuum random tree", diameter+random;
`au:Alemany_Puig` — nothing on the largest caterpillar in random trees (closest: Disanto et
al. 1202.5668, largest Colless-unbalanced fringe subtree of binary trees, a different
notion). Web: "largest caterpillar subtree random tree", "caterpillar distance expected" —
nothing matching. The finite identity on Left to Solve (6 Dec 2026, inside the window) is a
different statement and is already credited by the entry; the asymptotic result is not on
that page. Classification NO-EARLIER-MATCH for the scaling limit and the $`\sqrt n`$ term.

## 6. Reproducibility

`python3 partials/wave-47-6-caterpillar-deletion-crt/checks/check-caterpillar-deletion.py`
→ exit 0, 0.09 s, output as in the file (matches baseline). Code read: brute-force path
identity for $`n\le10`$ (counts checked against A000055), A000081 recursion, bisection for
$`\rho`$ (agrees with Otter's constant 0.3383218568992), truncations negligible at 12 digits.
MIXED: the theorem does not use it; the displayed decimal 3.975307493630 does.
Reproducibility section added.

## 7. Changes made

- 90a7baa [Wave 47.6] Make the sqrt(n) coefficient explicit and add credit and replay

## 8. Open gaps and coordinator requests

No gap. Requested `catalog.tsv` scope / `RANKING.md` blurb: "MathOverflow 432230: largest connected induced caterpillar in a uniform free unlabelled tree has Brownian CRT scaling 3.975307493630 times the standard-excursion diameter; hence E C_n = n − 6.6431·√n + o(√n), also for non-caterpillars. The exact finite mean identity (Left to Solve, Lean, 6 Dec 2026) is credited and not counted." Rank 155 looks reasonable.
