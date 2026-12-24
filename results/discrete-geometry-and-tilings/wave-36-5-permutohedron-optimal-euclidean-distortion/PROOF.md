> **ID:** `Wave 36.5` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2024
> **Target / Source:** [MathOverflow 467768](https://mathoverflow.net/q/467768)
> **Verification Status:** ✅ `KiwiLean.Wave36_5Closure.wave36_5_ranked_closure` verifies the literal product-of-maxima distortion minimum and uniqueness up to similarity for every `N ≥ 2`, including standard-orbit attainment and the universal lower bound in every real inner-product space. The strict thirteen-module cold replay passed with 66 allowed-axiom reports and no external computation. [Lean scope and replay](../../../formalization/WAVE36-5-SCOPE.md).
> **Scope & Prior-Work Credit:** The n=4 value √2·3/√5 was formalized in Lean in the public open-math-agents repository (PR #125142 opened Nov 29, 2026, closed and moved to batch PR #171999, merged Dec 2, 2026). Retained scope: arbitrary n and uniqueness up to similarity; the inversion inequality (Durbin–Stuart 1951) and the weighted interchange spectral gap (Caputo–Liggett–Richthammer 2010) are prior.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-36-5.md)

---

# The permutohedron is the unique optimal Hilbert embedding of its graph metric

**Published target.** [MO467768, Question 1 (2024)](https://mathoverflow.net/questions/467768/does-the-permutohedron-satisfy-any-minimal-distortion-property-for-graph-metric-v)
asks whether the usual permutohedron realizes minimum Euclidean
distortion for the adjacent-transposition Cayley graph of S_n, possibly
under a symmetry restriction. It does so without any symmetry or
dimension restriction. Among Hilbert embeddings it is unique up to
similarity on its affine span. The source's separate suggestions about
other polytopes are not treated here.

## Statement

**Setup and notation.** Let $`n\ge2`$ and let $`\Gamma_n`$ be the Cayley graph of
$`S_n`$ with respect to the adjacent transpositions $`s_i=(i,i+1)`$, $`1\le i\le n-1`$,
acting on the right: a permutation $`g`$ is written as the word $`g(1)\cdots g(n)`$ and
$`g s_i`$ swaps the entries in positions $`i,i+1`$. Its graph (shortest-path) metric is
$`d(g,h)=\mathrm{inv}(g^{-1}h)`$, the number of inversions. The *standard permutohedron
embedding* is $`\iota(g)=(g^{-1}(1),\dots,g^{-1}(n))\in\mathbb R^n`$ (coordinate $`a`$ is
the position of the label $`a`$); its image is the vertex set of the usual
permutohedron and its edges are exactly the images of the edges of $`\Gamma_n`$. For an
injective map $`f`$ from a finite metric space $`(M,d)`$ into a Hilbert space
$`\mathcal H`$ the *distortion* is
$`\mathrm{dist}(f)=\max_{x\ne y}\frac{\|f(x)-f(y)\|}{d(x,y)}\cdot\max_{x\ne y}\frac{d(x,y)}{\|f(x)-f(y)\|}`$,
and $`c_2(M)=\min_f \mathrm{dist}(f)`$ is the least Euclidean distortion (the minimum is
attained since $`M`$ is finite and the problem reduces to a compact set of Gram matrices).
Distortion is invariant under similarities of $`\mathcal H`$, so we may rescale $`f`$ to
be *nonexpansive* ($`\|f(x)-f(y)\|\le d(x,y)`$); then
$`\mathrm{dist}(f)=\max_{x\ne y} d(x,y)/\|f(x)-f(y)\|`$. For a graph path metric,
nonexpansion is equivalent to all edge images having length at most one.

**Theorem.** For every $`n\ge2`$,

```math
c_2(\Gamma_n)=\mathrm{dist}(\iota)=\sqrt{\frac{3n(n-1)}{2(n+1)}} ,
```

and a map $`f:S_n\to\mathcal H`$ into any real Hilbert space has
$`\mathrm{dist}(f)=c_2(\Gamma_n)`$ if and only if
$`f(g)=t+\lambda\,\Phi\big(\iota(g)-\tfrac{n+1}2\mathbf 1\big)`$ for all $`g`$, for some
$`t\in\mathcal H`$, $`\lambda>0`$ and a linear isometry $`\Phi`$ from the hyperplane
$`\{x\in\mathbb R^n:\sum_a x_a=0\}`$ into $`\mathcal H`$, i.e. iff $`f`$ is the standard
permutohedron embedding followed by a similarity (labelling preserved). In particular no symmetry or dimension restriction is needed,
and the optimum is attained in every dimension $`\ge n-1`$.

(Small cases: $`n=2`$ gives distortion $`1`$; $`n=3`$ gives $`3/2`$, the regular
hexagon for $`\Gamma_3=C_6`$; $`n=4`$ gives $`\sqrt{18/5}=\sqrt2\cdot 3/\sqrt5`$.)

We use the convention that a map is rescaled to be nonexpansive,
and the distortion is the maximum of graph distance divided by
image distance. For a graph path metric nonexpansion is equivalent
to edge lengths at most one.

## The upper bound from inversion triangles

Use the standard orbit map with coordinate a equal to the position
of label a, namely g^{-1}(a) in the word g(1),…,g(n). This
convention matches right multiplication by adjacent position swaps,
so an edge changes two coordinates by one and has length √2.
Divide by √2. Left multiplication relabels the coordinates,
so it is enough to compare the identity and an inverse permutation $`\pi`$.
Let $`k`$ be its number of inversions and
$`S=\sum_i(i-\pi_i)^2`$; the distance in the graph is $`k`$ and
the normalized squared distance in the orbit map is $`S/2`$.

Classically,

```math
S/2=\sum_{i<j:\pi_i>\pi_j}(j-i).
```

For a quick proof, sorting by adjacent inversion swaps shows that the
sum of the *value* differences over inversions equals $`S/2`$:
each inverted label pair is crossed once, and $`S/2`$ drops by the
value difference when adjacent inverted entries are swapped
(if positions $`i,i+1`$ carry values $`x>y`$, the swap changes $`S`$ by
$`(i-y)^2+(i+1-x)^2-(i-x)^2-(i+1-y)^2=-2(x-y)`$).
Apply the result to $`\pi^{-1}`$ (which has the same $`S`$) to get the displayed index formula.

In the inversion graph (vertices the positions, edges the inverted pairs), let $`T_j`$ be
the number of position triples inducing
$`j`$ inversion edges. The span beyond one of each inverted pair, $`j-i-1`$, counts
exactly the triples whose extreme positions form an inversion.
Such a triple has two or three inversion edges and vice versa
(if the extreme pair $`i<j`$ is not inverted, the middle entry is inverted with at most
one of the two extremes).
Thus $`S/2=k+T_2+T_3`$, while

```math
3(T_2+T_3)\ge T_2+3T_3
=\sum_v\binom{d(v)}2\ge 2k^2/n-k .
```

Here $`d(v)`$ is the degree in the inversion graph; the middle equality counts pairs of
inversion edges sharing a vertex (one per triple with two edges, three per triangle).
The last step is Cauchy–Schwarz, $`\sum_v d(v)^2\ge(2k)^2/n`$. Since $`k\le n(n-1)/2`$,

```math
\frac S2\ge \frac{2k}{3}+\frac{2k^2}{3n}
\ge \frac{2(n+1)k^2}{3n(n-1)}.
```

Equality for $`k>0`$ is attained precisely by the reversal permutation
$`w_0`$ (the second inequality is strict unless $`k=n(n-1)/2`$). Hence
$`d(g,h)/\|\iota(g)-\iota(h)\|_{\text{norm}}\le\sqrt{3n(n-1)/(2(n+1))}`$ for all
$`g\ne h`$, with equality exactly when $`h=gw_0`$, and the normalized embedding is
nonexpansive (edges have length one). This estimate is the relevant classical finite
[Durbin–Stuart rank-correlation inequality](https://doi.org/10.1111/j.2517-6161.1951.tb00095.x)
in inversion form, not a novelty claim.

## A sharp lower bound for all Hilbert maps

Put $`w_i=i(n-i)`$ on the adjacent generator $`s_i=(i,i+1)`$.
The one-label walk is the weighted path on positions $`\{1,\dots,n\}`$ (the label at
position $`x`$ moves to $`x\pm1`$ at rate $`w_x`$, resp. $`w_{x-1}`$). Its Laplacian on
functions $`p`$ of $`x`$ has the form

```math
(Lp)(x)=w_{x-1}(p(x)-p(x-1))+w_x(p(x)-p(x+1)).
```

(Since $`w_0=w_n=0`$ the formula needs no boundary convention.)
It preserves degree at most $`j`$ and takes $`x^j`$ to $`j(j+1)x^j`$
plus terms of smaller degree. Indeed $`w_{x-1}-w_x=2x-(n+1)`$
and the two leading quadratic weight terms are each $`-x^2`$;
the two first differences give $`2j+2\binom j2=j(j+1)`$.
Evaluation of polynomials of degree at most $`n-1`$ is a basis, so the
spectrum is $`\{j(j+1):0\le j\le n-1\}`$ (all simple), the
first positive eigenvalue is 2 and its eigenspace is spanned by
$`v_x=x-(n+1)/2`$ ($`Lv-2v`$ is constant and antisymmetric under $`x\mapsto n+1-x`$,
hence zero).

The interchange walk on $`S_n`$ with rates $`w_i`$ (generator
$`(\mathcal L F)(g)=\sum_i w_i(F(g)-F(gs_i))`$, Dirichlet form
$`\mathcal E(F)=\tfrac12\sum_i w_iE_g|F(gs_i)-F(g)|^2`$ for the uniform measure) has the same gap
by [Caputo–Liggett–Richthammer's weighted spectral-gap theorem](https://arxiv.org/abs/0906.1238).
For the equality case, here is an elementary argument for a weighted
path that also identifies the gap eigenspace. It proves, by induction on $`n`$, the
following statement for **every** choice of positive weights $`w_1,\dots,w_{n-1}`$ on the
path (this generality is needed, because the induction step deletes the last edge and
keeps the other weights unchanged): *the spectral gap of the interchange process equals
the gap $`\lambda`$ of the one-label walk, and every eigenfunction of the interchange
process with eigenvalue $`\lambda`$ is a function in $`U`$ below.*
The subspace $`U`$ spanned
by functions of the position of one specified label (over all labels)
is invariant. Its eigenvalues come from the weighted path:
use each path eigenfunction of position for each label as generators
of $`U`$. A function orthogonal to $`U`$ has zero conditional mean given
the label at the last position (the indicator of "label $`a`$ at position $`n`$" lies in $`U`$). Delete that position and its edge
and apply induction to the permutations of the other labels within
each such conditional class. Its Dirichlet form is at least the
shorter path gap times its squared norm. The shorter path gap is
strictly larger: extend a mean-zero first eigenvector $`\psi`$ of the shorter
path by its endpoint value. The energy does not change, whereas the
variance sum after centering strictly increases (it becomes
$`\sum_{x<n}\psi(x)^2+\frac{n-1}{n}\psi(n-1)^2`$), because a nonzero
path eigenvector cannot vanish at its endpoint (the endpoint
equation and then the path equations would force every entry zero).
The case of a one-vertex shorter path never needs this comparison:
at $`n=2`$ all functions are in $`U`$. This proves the claimed gap by
induction and shows that all first eigenfunctions lie in $`U`$. Inside $`U`$, writing
$`u=\sum_a\phi_a(g^{-1}(a))`$ and expanding each $`\phi_a`$ in the path eigenbasis
splits $`u`$ into eigenfunctions with the distinct eigenvalues $`j(j+1)`$; hence the
eigenvalue-2 eigenspace of the interchange process with $`w_i=i(n-i)`$ is exactly
$`\{g\mapsto\sum_a c_a v_{g^{-1}(a)}\}`$, of dimension $`n-1`$.

Let $`f:S_n\to\mathcal H`$ be any edge-nonexpansive map and write
$`\bar f`$ for its uniform mean. Hilbert-valued Poincaré
(finite-dimensional image span is enough; apply the scalar inequality to each coordinate
in an orthonormal basis and add) gives

```math
2E_g\|f(g)-\bar f\|^2
\le \tfrac12\sum_i w_i E_g\|f(gs_i)-f(g)\|^2
\le \tfrac12\sum_iw_i.
```

Using $`\|a-b\|^2\le2\|a\|^2+2\|b\|^2`$ and invariance under reversal
($`g\mapsto gw_0`$ preserves the uniform measure),

```math
E_g\|f(gw_0)-f(g)\|^2
\le4E_g\|f(g)-\bar f\|^2
\le\sum_i i(n-i)=\frac{n(n^2-1)}6.
```

All these pairs lie at graph distance $`n(n-1)/2`$, so some $`g`$ has
$`\|f(gw_0)-f(g)\|^2\le n(n^2-1)/6`$ and any distortion
has the lower bound stated in the theorem:
$`\big(n(n-1)/2\big)^2\big/\big(n(n^2-1)/6\big)=3n(n-1)/(2(n+1))`$. The standard embedding
attains it in every dimension $`n-1`$ or greater.

### Equality identifies the embedding

An optimal rescaled map must have equality above (otherwise the minimum over $`g`$ of
$`\|f(gw_0)-f(g)\|^2`$ would be smaller than $`n(n^2-1)/6`$). In particular
all edge image lengths are one (all $`w_i>0`$), and every centered
coordinate of $`f`$ is a gap eigenfunction. These are precisely the
linear combinations of $`g\mapsto v_{g^{-1}(a)}`$ over labels $`a`$,
by the path gap eigenspace and the conditional-class argument.
Thus $`f(g)-\bar f=\sum_a h_a v_{g^{-1}(a)}`$ for Hilbert vectors
$`h_a`$. Swapping neighboring labels $`a`$ and $`b`$ changes $`f`$ by
$`\pm(h_a-h_b)`$ (since $`v_{x+1}-v_x=1`$). Each pair of labels can be neighbors, so
$`\|h_a-h_b\|=1`$ for every distinct pair. Centering the $`h_a`$'s (allowed because
$`\sum_a v_{g^{-1}(a)}=\sum_x v_x=0`$),
their Gram matrix is $`(I-J/n)/2`$ (from $`\sum_b\|h_a-h_b\|^2=n\|h_a\|^2+\sum_b\|h_b\|^2=n-1`$:
$`\|h_a\|^2=(n-1)/(2n)`$ and $`\langle h_a,h_b\rangle=-1/(2n)`$). Because the vector of
$`v_{g^{-1}(a)}`$'s sums to zero, the linear map $`x\mapsto\sum_a x_ah_a`$ is
$`2^{-1/2}`$ times an isometry on the sum-zero hyperplane; this identifies $`f`$ with the
usual permutation orbit divided by $`\sqrt2`$, up to a rigid
isometry of the image span. Undoing the normalization gives uniqueness
up to similarity.

## Prior work and what is new

- **Inversion inequality.** In rank-correlation form, with
  $`\rho=1-6S/(n(n^2-1))`$ (Spearman) and $`\tau=1-4k/(n(n-1))`$ (Kendall), the upper-bound
  inequality $`S/2\ge 2(n+1)k^2/(3n(n-1))`$ is exactly $`\rho\le1-(1-\tau)^2/2`$, the
  upper half of the Durbin–Stuart inequality (J. Durbin and A. Stuart, *Inversions and
  rank correlation coefficients*, J. R. Stat. Soc. B 13 (1951) 303–309; stated as eq. (4)
  in Schreyer–Paulin–Trutschnig, [arXiv:1502.04620](https://arxiv.org/abs/1502.04620)).
  The proof above is a self-contained finite version; it is not claimed as new.
- **Weighted interchange gap.** That the interchange process on any weighted graph has the
  same spectral gap as the one-particle walk is Aldous' conjecture, proved by
  P. Caputo, T. M. Liggett and T. Richthammer, *Proof of Aldous' spectral gap conjecture*,
  J. Amer. Math. Soc. 23 (2010) 831–851 ([arXiv:0906.1238](https://arxiv.org/abs/0906.1238));
  for trees, hence weighted paths, it was known earlier (the CLR abstract describes their
  proof as extending the method used for trees; Handjani–Jungreis 1996, not re-opened here),
  and the inductive argument above is the standard tree/path recursion. The explicit path spectrum
  $`\{j(j+1)\}`$ for the weights $`i(n-i)`$ is a direct computation.
- **Method.** Lower-bounding Euclidean distortion by a Poincaré inequality against a
  "displacement" pairing ($`g\leftrightarrow gw_0`$) is the standard
  Enflo / Linial–London–Rabinovich dual-certificate method; in the form
  "$`c_2\ge`$ diameter × spectral gap / displacement" it is P.-N. Jolissaint and A. Valette,
  *$`L^p`$-distortion and $`p`$-spectral gap of finite graphs*
  ([arXiv:1110.0909](https://arxiv.org/abs/1110.0909)), whose unweighted bound is not sharp
  for $`\Gamma_n`$. The weights $`w_i=i(n-i)`$ are what make the certificate exact.
- **The question.** MO 467768 (asked March 2024) has no answer on the site (checked
  through the Stack Exchange API, Dec 2026). The public
  [Left to Solve formal statement](https://lefttosolve.com/p/mo-467768) is the four-letter
  case: edge-normalized permutohedron distortion $`3/\sqrt5`$ and the lower bound
  $`\sqrt2\cdot3/\sqrt5`$ for every map into some $`\mathbb R^m`$. A Lean proof of that
  statement was submitted as PR #125142 (Nov 29, 2026) of the public open-math-agents
  repository, closed unmerged and merged as part of batch PR #171999 (Dec 2, 2026); the
  repository pages were read through the GitHub web interface, the Lean file itself was not
  inspected.
- **What is new here.** The exact value of $`c_2(\Gamma_n)`$ for every $`n`$ (via the
  weighted certificate) and the characterization of all optimal Hilbert embeddings up to
  similarity. Targeted searches (arXiv, MathOverflow, the web, Left to Solve) found no
  earlier statement of either; this is a negative search result, not a priority
  certificate. This is unrelated to the adjacent Hall matching ranges of our earlier Wave 35.

## Reproducibility

The proof is complete without computation; both scripts are **SANITY-ONLY**.
See [`checks/REPLAY.md`](checks/REPLAY.md) for commands, expected output and runtimes.

- `python3 checks/permutohedron_distortion.py` — exact test of the inversion inequality and
  its equality case for $`2\le n\le 9`$, and a symbolic check of the leading coefficient
  $`j(j+1)`$ of the weighted path Laplacian through degree 20.
- `python3 checks/weighted_gap_certificate.py` — independent check (verification campaign)
  for $`2\le n\le 6`$: weighted interchange gap $`=2`$ with multiplicity $`n-1`$, gap
  eigenspace spanned by $`v_{g^{-1}(a)}`$, the dual certificate $`L_w-L_{w_0}\succeq0`$ with
  kernel of dimension $`n`$, and the brute-force distortion of the permutohedron.
