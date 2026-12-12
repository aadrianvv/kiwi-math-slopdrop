> **ID:** `Wave 43.5` · **Category:** Partial Theorem
> **Field:** Analysis, probability and optimization · **Source Year:** 2017
> **Target / Source:** [MathOverflow 280443](https://mathoverflow.net/q/280443)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay-disjoint-cayley-dense.py`](checks/replay-disjoint-cayley-dense.py), [`checks/replay-disjoint-cayley-small.py`](checks/replay-disjoint-cayley-small.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** SCOPE-CHANGED (catalog description only; the theorem below is verified) — [report](../../review/reports/wave-43-5.md)

---

# A uniform asymptotic for ordered edge-disjoint Cayley trees

**Source and scope.** [MathOverflow 280443, question 1](https://mathoverflow.net/questions/280443/the-number-of-labeled-pairs-of-edge-disjoint-trees-and-related-questions) asks for the number $`T_k(n)`$ of ordered $`k`$-tuples of pairwise edge-disjoint trees on $`[n]`$. The pair counts are old (J. W. Moon, [The second moment of the complexity of a graph](https://doi.org/10.1112/S0025579300004290), Mathematika 11 (1964) 95–98; [OEIS A291952](https://oeis.org/A291952)). Trees are spanning trees on the vertex set $`[n]`$ (so $`T_1(n)=n^{n-2}`$, as in the source), and tuples are ordered. The result below gives a uniform asymptotic through a growing window, including a non-Poisson correction. It is not a closed enumeration for arbitrary $`k,n`$ or an answer to the other five questions.

**Theorem.** Uniformly for $`1\le k\le n/100`$ as $`n\to\infty`$,

```math
\log\frac{T_k(n)}{n^{k(n-2)}}=
-k(k-1)-\frac{k(k-1)(2k-1)}{3n}
+O\!\left(\frac{k^2}{n}+\frac{k^4}{n^2}\right).
```

In particular, for $`k=o(\sqrt n)`$ one has the relative asymptotic

```math
T_k(n)=(1+o(1))\,n^{k(n-2)}
\exp\!\left[-k(k-1)-\frac{k(k-1)(2k-1)}{3n}\right].
```

The usual birthday-type factor $`\exp[-k(k-1)]`$ by itself loses a constant factor when $`k/n^{1/3}\to c>0`$ (the missing factor is $`\exp[-2c^3/3]`$).

## Sequential change of measure

Let $`p_{n,k}=T_k(n)/n^{k(n-2)}`$, the probability that $`k`$ independent uniform spanning trees on $`K_n`$ are disjoint. A graph $`H`$ of used edges has Laplacian $`L_H`$ and $`m=|E(H)|`$. On the orthogonal complement of the all-ones vector, the Laplacian of its unused-edge complement $`G`$ is $`nI-L_H`$. The matrix-tree theorem gives the one-step avoidance probability

```math
a(H)=\frac{\tau(G)}{n^{n-2}}=\prod_{j=2}^n(1-\lambda_j(H)/n).
```

All factors are nonnegative. At time $`i`$ in a disjoint sequence, $`m=i(n-1)`$ and $`\sum_{j=2}^n\lambda_j(H)=2i(n-1)`$. Therefore $`a(H)\le(1-2i/n)^{n-1}`$ by arithmetic–geometric means. Multiplying the conditional upper bounds for the independent draws gives

```math
\log p_{n,k}\le(n-1)\sum_{i=0}^{k-1}\log(1-2i/n).
```

For the lower bound generate a tree uniformly from the unused-edge graph at each step. Call this the sequential law. Each successful ordered tape of $`k`$ trees has sequential probability $`\prod_i 1/\tau(G_i)`$; multiplying by $`\prod_i a(H_i)`$ gives exactly its original independent probability. We use this equality only on tapes whose union degrees never exceed a cutoff, stopping the sequential experiment (and thereafter adding nothing) immediately after a crossing. Thus $`p_{n,k}`$ is at least the sequential expectation of $`\mathbf 1_{\mathrm{Good}}\prod_i a(H_i)`$, with Good meaning there was no crossing.

## Degree control without assuming independence in a tree

Set $`D=\lceil12k+5\log n\rceil`$. For all sufficiently large $`n`$, $`D<n/4`$. Before stopping, $`\|L_H\|\le2D`$, by the quadratic form bound $`\sum_{uv\in H}(f_u-f_v)^2\le2D\|f\|^2`$. The unused graph is connected and its restricted Laplacian $`L_G`$ is at least $`(n-2D)I`$. Fix a vertex $`v`$, and write $`S_v`$ for the Laplacian with only edges of $`G`$ incident to $`v`$. In the next uniform tree let $`C_v`$ be the number of such edges. By the weighted matrix-tree theorem, multiplying their weights by $`z`$ gives

```math
\mathbb E(z^{C_v}\mid H)=\det(I+(z-1)L_G^{-1/2}S_v L_G^{-1/2})
```

on the same restricted space. The determinant factors into Bernoulli generating functions: its matrix $`L_G^{-1/2}S_v L_G^{-1/2}`$ has spectrum in $`[0,1]`$ since $`0\le S_v\le L_G`$. The sum of those eigenvalues (the conditional mean) is at most $`c=2/(1-2D/n)`$, since $`\mathrm{tr}S_v\le2(n-1)`$. Consequently the conditional second moment is at most $`c+c^2`$ and $`\mathbb E(e^{C_v}\mid H)\le\exp(c(e-1))`$. These same upper bounds also hold after stopping, with $`C_v=0`$.

For each vertex, the stopped cumulative degree $`D_i(v)`$ at time $`i`$ hence has moment bounds $`\mathbb E D_i(v)\le ci`$ and $`\mathbb E D_i(v)^2\le c^2 i^2+c i`$. The latter follows by expanding the square at each step and using the first-moment bound. Iterating the exponential bound and taking a union bound over vertices gives

```math
\Pr_\mathrm{seq}(\mathrm{Bad})\le n\exp[-D+c(e-1)k]\le n^{-4},
```

because $`c\le4`$ and a crossing leaves the stopped degree above $`D`$.

## The quadratic Laplacian term

On Good, all $`0\le\lambda_j(H_i)/n\le2D/n`$. For these values, $`\log(1-u)\ge-u-u^2/[2(1-2D/n)]`$. Also

```math
\mathrm{tr}L_{H_i}^2=\sum_v D_i(v)^2+2i(n-1).
```

Using the degree second moments of the stopped process,

```math
\mathbb E_\mathrm{seq}[\mathrm{tr}L_{H_i}^2\mid\mathrm{Good}]
\le \frac{n(c^2 i^2+c i)}{1-n^{-4}}+2i(n-1).
```

Jensen's inequality for the conditional sequential expectation of $`\exp(\sum_i\log a(H_i))`$ now gives

```math
\log p_{n,k}\ge
\log(1-n^{-4})
-\frac{2(n-1)}n\sum_{i<k}i
-\frac{\sum_{i<k}[n(c^2i^2+ci)/(1-n^{-4})+2i(n-1)]}
{2n^2(1-2D/n)} .
```

Since $`c=2+O(D/n)`$, this lower bound equals

```math
-2\sum_{i<k}i-\frac{2}{n}\sum_{i<k}i^2
+O\!\left(k^2/n+k^3D/n^2+n^{-4}\right).
```

The upper bound has the same two leading terms, with error $`O(k^2/n+k^4/n^2)`$, by Taylor expansion and $`2k/n\le1/50`$. Finally $`k^3\log n/n^2=O(k^2/n+k^4/n^2)`$ by separating $`k<\log n`$ and $`k\ge\log n`$. Evaluating the two sums proves the assertion.

**Prior scope.** The one-step matrix-tree quotient and the fixed two-tree enumeration are classical. Searches by exact MO identifier, growing number of random Cayley trees, the uniform asymptotic and its cubic correction, and indexed proof repositories did not locate the same growing-window result. The estimate is proved for the exact ordered-tree count, but only asymptotically; cases with $`k`$ comparable to its maximal feasible size are not settled.

No statement is made here for $`k>n/100`$; in particular nothing is proved about linear
densities $`k=\alpha n`$ beyond the upper bound $`\log p_{n,k}\le(n-1)\sum_{i<k}\log(1-2i/n)`$
of the next section, which holds for every $`k`$.

## The full first correction for fixed $`k`$

For fixed $`k`$, the same method gives the sharper expansion

```math
\log\frac{T_k(n)}{n^{k(n-2)}}=
-k(k-1)-\frac{k(k-1)(8k-7)}{12n}
+O_k\!\left(\frac{\log^2 n}{n^2}\right).
```

Here is the extra calculation. Before stopping, the star centered at $`v`$ in the unused graph has $`d=n-1-\deg_H(v)`$ edges. Consequently $`\mathrm{tr}S_v=2d`$ and $`\mathrm{tr}S_v^2=d^2+3d`$, by the degrees and number of edges of a star. The eigenvalues of $`L_G^{-1/2}S_vL_G^{-1/2}`$ equal those of $`S_v^{1/2}L_G^{-1}S_v^{1/2}`$, including zero multiplicity. The latter is between $`S_v/n`$ and $`S_v/(n-2D)`$ in positive-semidefinite order, so its trace is $`2+O(D/n)`$ and the trace of its square is $`1+O(D/n)`$. The conditional Bernoulli formula therefore gives $`\mathbb E C_v=2+O(D/n)`$ and $`\mathbb E C_v^2=5+O(D/n)`$ prior to stopping.

At each fixed $`i`$ the stopped degree has $`\mathbb E D_i(v)=2i+O_k(D/n)`$ and $`\mathbb E D_i(v)^2=4i^2+i+O_k(D/n)`$. Expand the degree square, conditioning on the previous trees; the terms lost on stopped histories cost $`O_k(n\,\Pr(\mathrm{Bad}))`$ since degrees never exceed $`n-1`$. Conditioning on Good changes the second moment by $`O(n^2\Pr(\mathrm{Bad}))`$. Hence on Good the expected Laplacian second trace is $`n(4i^2+3i)+O_k(D)`$.

For fixed $`k`$, on Good the residual $`\sum_i\log a(H_i)+2\sum_i i`$ is uniformly $`O_k(D/n)`$. Expand the logarithm through its quadratic Laplacian term; the cubic-and-higher remainder is $`O_k(D^2/n^2)`$, since the top eigenvalue is $`O(D)`$ and $`\mathrm{tr} L_H^2=O_k(nD)`$. Expanding the subsequent exponential around zero yields the same error bound. In computing the unconditional probability one may ignore the bad histories up to absolute error $`O(n^{-4})`$: extend the sequential law past the cutoff (until disconnection if necessary) and use that its total bad mass is unchanged and its pathwise Radon–Nikodym multiplier is at most 1. The leading probability tends to a strictly positive constant for fixed $`k`$, so this error is also harmless in the logarithm. Thus the $`1/n`$ coefficient in the log is $`\sum_{i<k}[2i-(4i^2+3i)/2]=-\sum_{i<k}(2i^2-i/2)`$, as claimed. For $`k=2`$ it also agrees with the exact two-tree recurrence reproduced in the companion check; this fixed-pair check is not independent novelty credit.

## Prior work and what is new

- Pairs: Moon (1964, above) counts pairs of labelled trees on $`[n]`$ with exactly $`m`$ common
  edges; the number of common edges of two uniform trees is asymptotically Poisson(2), so
  $`p_{n,2}\to e^{-2}`$ (new proof and extensions in M. Bóna, F. Burghart and S. Wagner,
  [arXiv:2501.18570](https://arxiv.org/abs/2501.18570)). The pair counts are A291952
  (M. Alekseyev, from Moon's formula, in the comments on the source question).
- Tools: the matrix-tree theorem and its weighted form; the fact that the number of edges of a
  uniform spanning tree inside a fixed edge set is a sum of independent Bernoulli variables
  (the determinantal property of the uniform spanning tree, R. Burton and R. Pemantle,
  Ann. Probab. 21 (1993) 1329–1371), which is what the generating-function determinant above
  expresses.
- Searches (arXiv, Zenodo, MathOverflow, OEIS, web; December 2026; queries in the review report)
  found no asymptotic for $`k\ge3`$ edge-disjoint uniform spanning trees of $`K_n`$, fixed or
  growing; the source question has no answers.

What this writeup adds: the uniform expansion for $`1\le k\le n/100`$ with the cubic
correction $`-k(k-1)(2k-1)/(3n)`$, and the full $`1/n`$ term $`-k(k-1)(8k-7)/(12n)`$ for fixed
$`k`$ (which gives $`-3/(2n)`$ for pairs, matching Moon's exact counts numerically).

## Reproducibility

The proof is analytic; the bundled scripts are sanity checks (SANITY-ONLY). From the
repository root, with Python 3 and no extra packages:

- `python3 partials/wave-43-5-disjoint-cayley-trees-uniform-asymptotics/checks/replay-disjoint-cayley-small.py`
  (about 0.5 s): enumerates all labelled trees for $`n\le7`$ by Prüfer codes, checks the
  matrix-tree avoidance counts against direct pair counts (12, 1140, 147240, 27351240 =
  A291952), prints the ordered triple count 66240 for $`n=6`$, and evaluates the exact pair
  counts for $`n=32,\dots,256`$ through the forest inclusion–exclusion, printing
  $`n(\log p_{n,2}+2)`$: −1.620193, −1.557265, −1.527973, −1.513827, approaching the predicted
  $`-3/2`$.
- `python3 partials/wave-43-5-disjoint-cayley-trees-uniform-asymptotics/checks/replay-disjoint-cayley-dense.py`
  (about 0.6 s): exact edge-marginal (effective resistance) identities and the AM–GM bound
  $`\tau(G)\le n^{-1}(2|E(G)|/(n-1))^{n-1}`$ on random subgraphs for $`n\le7`$; last line
  `974 exact edge marginal replays; greedy AM-GM bound also checked`.
