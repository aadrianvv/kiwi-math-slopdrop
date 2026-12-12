> **ID:** `Wave 47.6` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2022
> **Target / Source:** [MathOverflow 432230](https://mathoverflow.net/q/432230)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-caterpillar-deletion.py`](checks/check-caterpillar-deletion.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-47-6.md)

---

# The largest caterpillar in a uniform unlabelled tree

**Asymptotic advance on [MathOverflow 432230 (2022)](https://mathoverflow.net/questions/432230/average-of-least-number-of-vertices-to-delete-to-obtain-a-caterpillar-tree).** For a uniform free unlabelled tree of size $`n`$, let $`C_n`$ be its minimum vertex deletions to leave a connected induced caterpillar, and $`M_n=n-C_n`$. Put

```math
b=2+\sum_{j\ge2}T(\rho^j),\qquad \mu=1+\sum_{j\ge2}\rho^jT'(\rho^j),
```

where $`T`$ is the rooted unlabelled tree series and $`\rho`$ its radius, with $`T(\rho)=1`$. Denote by $`D_e`$ the diameter of the real tree coded by the standard excursion of length one, with distance $`e(s)+e(t)-2\min_{[s,t]}e`$. Then

```math
\frac{M_n}{\sqrt n}\ \Longrightarrow\ \frac{2b}{\sqrt\mu}D_e,\qquad
\mathbb{E} C_n=n-\frac{2b}{\sqrt\mu}\,\mathbb{E}D_e\,\sqrt n+o(\sqrt n).
```

The factor $`2b/\sqrt{\mu}`$ is approximately 3.975307493630.
With this normalization $`\mathbb{E}D_e=\tfrac23\sqrt{2\pi}=\tfrac43\sqrt{\pi/2}\approx1.671086`$: $`2D_e`$ is the diameter of Aldous's CRT, the limit of $`n^{-1/2}`$ times the diameter of a uniform labelled tree, whose mean is $`\tfrac43\sqrt{2\pi}`$ (Szekeres 1983; Aldous 1991; see M. Wang, *Height and diameter of Brownian tree*, Electron. Commun. Probab. 2015, [arXiv:1503.05014](https://arxiv.org/abs/1503.05014), and the table of Broutin–Flajolet). Hence $`\mathbb{E}C_n=n-\kappa\sqrt n+o(\sqrt n)`$ with $`\kappa=\tfrac{8b}{3}\sqrt{\pi/(2\mu)}\approx6.6431`$ *(value of $`\mathbb{E}D_e`$ and $`\kappa`$ added in the verification campaign)*.
Thus the displayed correction to $`n`$ has explicit positive coefficient, not just order $`\sqrt n`$. The exact finite mean and the deterministic degree-weighted path identity were already represented by an orbit-weighted rooted-tree statistic in [public Lean PR 209032](https://github.com/lefttosolve2/open-math-agents/pull/209032); no priority on that mean identity is asserted. The new part is the distributional limit and the first nontrivial asymptotic term, not a closed finite-$`n`$ expression.

## Deterministic path identity

For a path $`P`$ of a tree $`A`$, its closed radius-one neighborhood $`N[P]`$ induces a caterpillar. Conversely, the non-leaf vertices of any connected induced caterpillar form a path (take any convenient single-vertex or one-edge path for the few degenerate cases), so the caterpillar is contained in the neighborhood of some path of $`A`$. An off-path vertex touches at most one path vertex. Hence the largest size is

```math
M(A)=\max_P|N[P]|=2+\max_P\sum_{v\in P}(\deg_A(v)-1).
```

The second equality follows by subtracting twice the $`|P|-1`$ spine edges in the degree sum. It includes the one-vertex tree.

## Homogenizing the path weight in a rooted Pólya tree

Use the Boltzmann fixed-point skeleton from [Panagiotou and Stufler, §5.2](https://arxiv.org/abs/1502.07180). The unconditioned skeleton is a critical Poisson(1) Galton–Watson tree. At each skeleton vertex, independently of its skeleton offspring count $`\xi`$, for each $`j\ge2`$ add a Poisson number of $`j`$-cycles of subtrees, of mean $`T(\rho^j)/j`$; each such cycle gives $`j`$ identical children with a rooted Boltzmann subtree of parameter $`\rho^j`$. The assertion follows directly by factoring the SET cycle index, using $`T(\rho)=1`$. Thus if $`D`$ counts off-skeleton children and $`\zeta`$ all off-skeleton vertices attached at that skeleton vertex, $`\mathbb{E}D=\sum_{j\ge2}T(\rho^j)`$ and $`\mathbb{E}(1+\zeta)=\mu`$. The law of $`\zeta`$ has exponential moments (also from the same analytic cycle-index formula); both $`D`$ and $`\xi+D`$ do as well. At every skeleton vertex but the root, $`\deg_A-1=\xi+D`$; at the root the formula is off by one.

For a root-to-skeleton-vertex path of $`d`$ edges, let $`H(v)`$ sum the marks $`\xi+D`$ on its $`d`$ strict ancestors. Summing a test function of these marks over *all* skeleton vertices in generation $`d`$ has expectation equal to its expectation on $`d`$ independent samples where $`\xi`$ is replaced by its size-biased version and $`D`$ is unchanged. To see this, condition successively from the root: each ancestor with $`\xi=k`$ contributes $`k`$ choices of next vertex, so its independent joint mark distribution is tilted by $`\xi/\mathbb{E}\xi=\xi`$. The expectation of the size-biased count is $`\mathbb{E}\xi^2=2`$, so the mark mean is $`b`$. By exponential moments and the elementary Chernoff bound, the unconditioned probability some path at depth $`d\le n^{3/5}`$ has $`|H(v)-bd|>n^{2/5}`$ is at most $`\exp(-c n^{1/5})`$ for each $`d`$. Union-bound over those depths, then divide by the probability $`\Theta(n^{-3/2})`$ that the whole Boltzmann tree has size $`n`$ (the rooted-tree coefficient asymptotic used in that paper). The resulting failure probability is $`\exp(-c' n^{1/5})`$. The probability that the conditioned tree exceeds height $`n^{3/5}`$ is also $`\exp(-c''n^{1/5})`$ by their Theorem 1.2.

The maximum of $`\zeta+\xi`$ over skeleton vertices up to that height is at most $`n^{2/5}`$ except with exponentially small probability: the unconditioned expected count in each generation is one, its vertices have their own mark law, and the same normalization and union bound apply. Hence with these failure probabilities all skeleton paths satisfy their degree-sum estimate with error $`O(n^{2/5})`$. In detail, for endpoints $`x,y`$ and lowest common ancestor $`z`$, use $`H(x)+H(y)-2H(z)`$ plus the endpoint/ancestor marks; the latter adjustment is bounded by three maximum marks plus one. Extending an arbitrary path into forests off the skeleton contributes weight at most twice the size of the endpoint decorations plus a constant. A path missing the skeleton entirely is within a single decoration and has similarly bounded weight. The ordinary diameter differs from the skeleton diameter by at most twice that maximum decoration size. Consequently

```math
M(A_n)=b\,\mathrm{diam}(A_n)+O(n^{2/5})
```

off an event of stretched-exponentially small probability, for a uniform rooted tree $`A_n`$. The rooted diameter tail bound and the deterministic bound $`M(A_n)\le n`$ imply in particular $`\mathbb{E}[M(A_n)^2]\le K n`$ uniformly. The metric result in Panagiotou–Stufler, with offspring variance 1 and limiting skeleton fraction $`1/\mu`$, gives $`\mathrm{diam}(A_n)/\sqrt n\Rightarrow2D_e/\sqrt\mu`$.

## Free trees and convergence of expectations

Use [Stufler, Theorem 1.3](https://arxiv.org/abs/1412.6333): up to exponentially small total variation error, the free tree is obtained by gluing the root of a Pólya tree of size $`K_n=n+O_p(1)`$ (conditionally uniform given that size) and a tree with $`O_p(1)`$ vertices. Gluing a tree with $`s`$ additional vertices at a vertex changes $`M`$ by no more than $`s+1`$: intersect a path in the larger tree with the original tree; if the intersection is nonempty it is a path, otherwise its neighborhood in the old tree can contain only the gluing vertex. This transfers the distributional limit.

For expectation a tight remainder alone is insufficient. Here is a separate second-moment bound. In the proof of that same coupling, the cycle-pointed free tree is in one of the classes $`S,V,E`$ (fixed-vertex point, symmetric vertex center, symmetric edge center), with probability of $`E`$ exponentially small. In $`S`$ and $`V`$, at the distinguished vertex there are $`f_n`$ fixed attachments, which are uniform rooted Pólya trees conditional on the attachment partition, and $`H_n`$ other vertices. Stufler's Lemmas 9.6 and 9.7 bound $`\mathbb P(f_n\ge x)`$ and $`\mathbb P(H_n\ge x)`$ by $`O(n^{3/2}\gamma^x)`$ for $`\gamma<1`$. Thus both have second moments $`O(\log^2 n)`$. The paper explicitly gives the conditional Pólya law in the proof of Lemma 9.4 and the analogous argument for Lemma 9.5. A path meets at most two of the fixed attachments; away from the distinguished vertex its contributions in each attachment are bounded by the largest caterpillar there plus a constant. The remaining contributions, including the root and its off-path children, cost at most $`O(H_n+f_n+1)`$. Therefore its squared maximum is bounded by a constant times $`\sum_i M(A_i)^2+(H_n+f_n+1)^2`$. Given the partition, the expectation of the sum is at most $`K\sum_i |A_i|\le Kn`$ by the rooted bound, and the exceptional $`E`$ contribution is exponentially small times $`n^2`$. This gives $`\mathbb E M_n^2=O(n)`$, hence uniform integrability of $`M_n/\sqrt n`$, and the claimed expectation follows.

The same asymptotic mean holds conditional on the tree being non-caterpillar, a second mean displayed in the original post. Indeed every unlabelled caterpillar is encoded by a spine and a sequence of positive sizes (the spine vertices together with their attached leaves), so their number is at most the $`2^{n-1}`$ compositions of $`n`$. The total number of free trees grows as a positive constant times $`\rho^{-n}n^{-5/2}`$ (see the enumeration in [Stufler, §9](https://arxiv.org/abs/1412.6333)), and $`2\rho<1`$. Therefore the conditioning event excludes an exponentially small fraction, and its effect on the expectation is exponentially small times $`n`$.

## Prior work and what is new

The source (MO 432230, 11 Oct 2022) asks for $`\mathbb{E}C_n`$ and has no answer. The finite identity "$`\mathbb{E}C_n`$ equals an orbit-weighted rooted-tree mean" is the Lean-checked solution of the Left to Solve problem `mo-432230` (pull request 209032 of `lefttosolve2/open-math-agents`, credited there on 6 December 2026); that page states no asymptotics. The scaling limit of Pólya trees and its constant $`\sqrt\mu/2`$ (Le Gall normalization) are Panagiotou–Stufler, Theorem 1.1 and (5.8) (first proved by Haas–Miermont, Ann. Probab. 2012), the height tail is their Theorem 1.2, and the free-tree coupling and Lemmas 9.3–9.7 are Stufler, *The continuum random tree is the scaling limit of unlabelled unrooted trees* (arXiv:1412.6333). What this writeup adds: the path identity $`M=2+\max_P\sum(\deg-1)`$, the concentration $`M(A_n)=b\,\mathrm{diam}(A_n)+O(n^{2/5})`$, hence the distributional limit of $`M_n/\sqrt n`$ and the $`\sqrt n`$ term of $`\mathbb{E}C_n`$ (also conditional on non-caterpillars).

The original finite-size question and the earlier finite identity are credited separately. Searched the exact source ID, statistic name, weighted Pólya diameter and known public Lean proofs; no matching limiting theorem located. The CRT and sampling inputs are explicitly cited and prior; the new step is the degree-weighted extremal path estimate and its integrability transfer. This is a proof draft, not a peer-review or priority claim.

## Reproducibility

Computation role: the theorem (with the constant written as a series) does not use the
computation; the decimal values of $`\rho, b, \mu`$ and $`2b/\sqrt\mu`$ come from the script.

```
python3 checks/check-caterpillar-deletion.py
```

Standard library only; runtime about 0.1 s. Expected output:

```
201 unlabelled free trees: exhaustive subset optimum agrees with weighted path maximum.
rho=0.338321856899, b=2.191837403197, mu=1.216004561824, CRT scale=3.975307493630
```

The first line checks the path identity against brute-force search over all connected
induced subsets for every free tree with at most 10 vertices; the second evaluates the
constants from the rooted-tree counts (OEIS A000081, 90 terms, $`j<40`$ in the sums).
