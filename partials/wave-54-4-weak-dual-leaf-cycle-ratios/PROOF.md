> **ID:** `Wave 54.4` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2021
> **Target / Source:** [arXiv:2105.02361](https://arxiv.org/abs/2105.02361)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits source §5 path/star/broom duals; retained scope is the joint fixed-leaf asymptotic outside inherited cases.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-54-4.md)

---

# 54.04 | Sharp cycle-parity growth at a fixed weak-dual leaf count

**Theorem.** For every fixed $`\ell\ge2`$, among 2-connected
outerplanar graphs with $`N`$ bounded faces and $`\ell`$ leaves in the
weak dual, the largest ratios, with positive denominator, have orders

```math
\max c_o/c_e=\Theta_\ell(N^{\ell-2}),\qquad
\max c_e/c_o=\Theta_\ell(N^{\lfloor\ell/2\rfloor}).
```

Here $`c_e,c_o`$ count simple even and odd cycles. The lower bounds
hold for every sufficiently large $`N`$ with $`\ell`$ fixed.
This addresses the leaf-count direction of Higashitani–Matsumoto,
[§5](https://arxiv.org/html/2105.02361#S5), giving sharp fixed-leaf
exponents and the odd/even leading constant for $`\ell\ge3`$,
not exact finite maxima and not the
different claw-free conjecture. Treat the slot as substantial partial
to the broad leaf-count request.

## Reduction to bit-labeled trees

Use the authors' correspondence between cycles and nonempty
connected vertex sets of the weak-dual tree $`T`$: a set gives
the boundary of the union of its faces, and the cycle recovers
the faces inside it. Each glued edge appears twice among the
face boundaries and hence contributes zero modulo two. Thus
marking the odd faces reduces the problem to counting $`O,E`$,
connected vertex sets with odd and even numbers of marks.

Conversely, an arbitrary tree with prescribed marks can be
realized as a weak dual with the prescribed face parities.
For each vertex choose a polygon with enough pairwise disjoint
designated sides for the incident tree edges, and with parity
chosen by the mark. Attach all child polygons along their
designated parent side. This recursively inserts a polygonal
path outside a boundary edge, retains the edge as a chord, and
preserves the simple outer boundary. The result is a simple
2-connected outerplane graph and has exactly the named weak
dual and face parities. The polygon sizes can be at most
$`2\deg(v)+5`$, so the total graph order is comparable to $`N`$.

## Upper bound for odd cycles over even cycles

A connected vertex set of a tree is the convex hull of its
own leaves (a singleton determines itself). For a nonsingleton
connected set, each of its leaves can be extended away from the
set to a distinct original tree leaf, unless it is already one.
The components outside the set are attached in at most one
position, which proves the distinctness. Thus the set has
at most $`\ell`$ leaves, and $`O+E=O_\ell(N^\ell)`$.

Suppressing the degree-two vertices of $`T`$ leaves at most
$`2\ell-2`$ vertices and $`2\ell-3`$ edges. So $`T`$ has a path
with $`\Omega_\ell(N)`$ vertices. Every interval on that path
is a connected set. Its total mark parity is even when its two
endpoints in the prefix-parity list have equal parity (choose
two distinct prefix positions). If there are $`p,q`$ prefixes
of each parity, there are $`\binom p2+\binom q2`$ such intervals,
which is quadratic in the path length uniformly over all
markings. Therefore $`E=\Omega_\ell(N^2)`$, as needed.

## Upper bound for even cycles over odd cycles

Assume at least one mark, equivalently $`O>0`$. For any
even connected set $`S`$ that includes a mark, it actually
includes at least two. The minimal tree connecting its marks
has a marked leaf. Cutting any edge along the corresponding
terminal limb splits $`S`$ into two connected sets each of odd
parity (the terminal-side component of $`S`$ contains exactly
that one mark). For each $`S`$, choose one such cut deterministically.

Of the two components of the *whole tree* after that edge cut,
at least one contains at most $`k=\lfloor\ell/2\rfloor`$ original
leaves; retain the odd set $`U`$ on the other side. The deleted
cut edge is incident to $`U`$. A connected vertex set in $`T`$
has at most $`\ell`$ boundary edges, since each component outside
it attaches by exactly one edge and contains an original leaf.
Hence for a given $`U`$ there are at most $`\ell`$ possible
cut edges to encode. In the small-leaf-side component, the
other odd set contains the endpoint of the cut as a prescribed
root. Every nonroot terminal in a rooted connected set extends
to a distinct original leaf of $`T`$ in that component (outward
paths cannot return by the cut edge). The root and the nonroot
terminals determine the set, so there are at most
$`\sum_{j=0}^k\binom Nj=O_\ell(N^k)`$ choices for this part. The
root alone covers the singleton case. Joining the two parts
recovers $`S`$, proving the desired fiber bound.

For an even connected set containing no marks, take a shortest
path from it to any mark and extend the set along that path up
to the first mark. The output is connected and has exactly
one mark, its path's far endpoint. Given the output and the
original point of attachment in $`S`$ (at most $`N`$ choices),
delete the unique joining path excluding the attachment
point to reconstruct $`S`$. This part contributes at most $`NO`$.
Together the two cases give $`E=O_\ell(N^k)O`$.

## Matching constructions

For $`O/E`$, take a spider with one odd marked center and
$`\ell`$ all-even arms with lengths differing by at most one.
The number of odd sets equals the product of arm lengths
plus one in each factor, hence is $`\Theta_\ell(N^\ell)`$.
The even sets are exactly the intervals in individual arms,
so there are $`\Theta_\ell(N^2)`$ of them.

For $`E/O`$, take adjacent odd marked centers, with respectively
$`k=\lfloor\ell/2\rfloor`$ and $`\ell-k`$ even arms, all of
near-equal lengths. These have $`\ell`$ total leaves, even for
$`\ell=2`$ (both centers then have degree two). Write $`A,B`$
for the products of the one-plus-arm lengths in the two groups.
An odd connected set includes precisely one center, so $`O=A+B`$.
An even set may include both, giving $`E\ge AB`$.
Since $`A=\Theta_\ell(N^k)`$ and $`B=\Theta_\ell(N^{\ell-k})`$,
the ratio is $`\Omega_\ell(N^k)`$. This proves sharpness.

**Prior boundary.** The source already proves the cycle to subtree
correspondence, treats particular dual trees including paths, stars
and brooms, and exhibits divergence without a fixed leaf-count
asymptotic classification. The general upper exponents and matching
bounds for every fixed leaf count are the proposed addition.

## Sharp leading constant in the odd/even direction

In fact for fixed $`\ell\ge3`$,

```math
\max c_o/c_e=\left(\frac{2}{\ell^{\ell-1}}+o_\ell(1)\right)N^{\ell-2}.
```

The balanced spider above gives the lower constant: each arm has
$`N/\ell+O_\ell(1)`$ vertices and its intervals number
$`\binom{a_i+1}{2}`$.

For the upper constant, choose a maximizing marked tree for each $`N`$.
The spider gives $`O/E\gg_\ell N^{\ell-2}`$.
Our previous upper bounds force $`O\gg_\ell N^\ell`$ and
$`E=O_\ell(N^2)`$. Let the core be the minimal connected vertex set
containing every vertex of degree at least three. Outside the core
are $`\ell`$ terminal arms of lengths $`a_i\ge1`$.
A connected set containing the core chooses a prefix of each arm
and there are exactly $`\prod_i(a_i+1)`$ such sets. A connected
set not containing the core omits some degree-three-or-more
vertex: otherwise connectedness forces it to contain their hull.
It lies in one component outside this vertex. Such a component
contains at most $`\ell-2`$ original leaves, and at most one leaf
of the connected set can extend out of that component through the
omitted vertex. Thus every set not containing the core has at most
$`\ell-1`$ leaves, and the total of these sets is $`O_\ell(N^{\ell-1})`$.

Consequently $`\prod_i(a_i+1)\gg_\ell N^\ell`$ and each $`a_i\gg_\ell N`$.
For a fixed arm, let $`x_i,y_i`$ be the number of its prefixes of
each parity (including the empty prefix). Whatever all other
prefixes contribute, at least $`\min(x_i,y_i)`$ choices give an
even full-core set. Hence

```math
\min(x_i,y_i)\prod_{j\ne i}(a_j+1)\le E=O_\ell(N^2).
```

Thus $`\min(x_i,y_i)=O_\ell(N^{3-\ell})=O_\ell(1)`$.
Even intervals lying wholly in arm $`i`$ number
$`\binom{x_i}{2}+\binom{y_i}{2}=\tfrac12a_i^2+O_\ell(N)`$.
This gives the upper estimate

```math
\frac{O}{E}
\le (1+o_\ell(1))\frac{2\prod_i a_i}{\sum_i a_i^2}
\le (1+o_\ell(1))\,\frac{2}{\ell^{\ell-1}}N^{\ell-2},
```

using AM–GM, Cauchy–Schwarz and $`\sum_i a_i\le N`$.

For comparison, if the outer boundary is required even, then for
fixed $`\ell\ge3`$ the odd/even maximum is only $`\Theta_\ell(N)`$.
The source's odd-chord bound gives $`O(N)`$ when an even chord
exists. In fact one gets $`O(N)`$ without that qualification: with an
even total mark count, an odd connected set has an incident cut edge
whose additive complementary branch outside the set has odd parity.
Adjoin that entire branch; the output is even, and the original set
is recovered by the output, the cut edge and the kept side. There
are at most $`2(N-1)`$ such reconstructions per output. For the lower
bound, start with the balanced spider and additionally mark one leaf.
Odd sets containing the hub but not that leaf still number
$`\Theta_\ell(N^\ell)`$. Even sets containing the hub must include
the whole marked arm, so there are $`O_\ell(N^{\ell-1})`$ of those,
and even sets missing the hub contribute at most $`O_\ell(N^2)`$.

## Prior work and what is new

- **Source.** A. Higashitani and N. Matsumoto, *The ratio of the numbers of odd and even cycles in outerplanar graphs*, Discrete Math. 346(4) (2023) 113285, arXiv [2105.02361](https://arxiv.org/abs/2105.02361). §5 (Concluding remarks): "It is a natural open problem to evaluate the ratio for 2-connected outerplanar graphs with other dual trees. In particular, it is of interest to evaluate the ratio using the number of leaves of a dual tree." Their results used or matched here: the cycle–subtree correspondence (proof of Theorem 3.1); Theorem 3.2 ($`c_o/c_e\le`$ number of odd chords when $`\partial G`$ is even and an even chord exists); Proposition 2.1(2), whose graphs $`L_m`$ have a path as weak dual and $`c_e/c_o=(m-1)/2`$, i.e. the case $`\ell=2`$ of the lower bound $`c_e/c_o=\Omega(N^{\lfloor\ell/2\rfloor})`$; Propositions 3.3–3.4 (path and star duals).
- **Standard ingredients.** A subtree of a tree is determined by its leaf set, and a tree with $`\ell`$ leaves has $`O_\ell(N^\ell)`$ subtrees; the even-interval count via prefix parities. These are elementary and not credited to a specific source.
- **What this writeup adds.** For every fixed number $`\ell\ge2`$ of weak-dual leaves: the exact growth orders $`\Theta_\ell(N^{\ell-2})`$ and $`\Theta_\ell(N^{\lfloor\ell/2\rfloor})`$ of the two maximal ratios (upper bounds by injections on marked subtrees, matching spider and double-spider constructions), the leading constant $`2/\ell^{\ell-1}`$ of the first for $`\ell\ge3`$, and the $`\Theta(N)`$ order of the first when the outer face is even. Not addressed: the leading constant of $`\max c_e/c_o`$, exact finite maxima, and bounds for individual dual trees. No later work on the leaf-count question was found (verification campaign, December 2026).
