> **ID:** `Wave 49.1` · **Category:** Self-Posed Follow-Up
> **Field:** Algebra and coding · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/412516)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Coloopless fixed-rank theorem for N >= 8r^2 (r >= 3) and rank 3 (N >= 5); coloops-allowed bound (Lowen, MO answer 512226, 2026) and Merino et al. small cases credited.
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened and kernel-checked in Lean 4. Peer review remains open.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-49-1.md)

---

# Fewest bases of coloopless paving matroids: the two-outside-point construction

**Exact follow-up to [Shahab, MathOverflow 412516 (2021)](https://mathoverflow.net/questions/412516/lower-bounds-for-the-number-of-bases-of-a-paving-matroid).** Let $`r\ge3`$ and $`N\ge8r^2`$. Among rank-$`r`$ coloopless paving matroids on $`N`$ elements, the minimum number of bases is

```math
2\binom{N-2}{r-1}+\binom{N-2}{r-2}-P(N-2,r-2),
```

where $`P(h,k)`$ is the largest family of $`k`$-subsets of an $`h`$-set with pairwise intersection at most $`k-2`$. For $`k=1`$ on a nonempty ground set the convention is $`P(h,1)=1`$ (no two distinct singletons meet the stated inequality). The minimizers are exactly the matroids with a hyperplane $`H`$ of size $`N-2`$ and the remaining nonbases $`B\cup(E\setminus H)`$ indexed by a maximum such packing $`B\subset H`$. For rank $`3`$ the formula holds for all $`N\ge5`$: the minimum is $`(N-1)(N-3)`$ with a unique minimizer up to isomorphism. Rank $`4`$ gives the explicit packing value $`P(h,2)=\lfloor h/2\rfloor`$.

## Geometry of paving hyperplanes

Every $`(r-1)`$-set is independent in a rank-$`r`$ paving matroid, so it lies in a unique hyperplane. Distinct hyperplanes meet in at most $`r-2`$ elements. Each $`r`$-set that is not a basis lies in a unique hyperplane. If $`h=N-s`$ is the largest hyperplane size, colooplessness gives $`s\ge2`$.

Let $`H`$ be a largest hyperplane. Every $`r`$-set with $`r-1`$ points in $`H`$ and one outside is a basis, giving $`s\binom{N-s}{r-1}`$. A separate bound comes from writing $`\mathcal H`$ for all hyperplanes:

```math
\sum_{F\in\mathcal H}\binom{|F|}{r-1}=\binom N{r-1},
\qquad
\sum_{F\in\mathcal H}\binom{|F|}{r}
\le \frac{h-r+1}{r}\binom N{r-1}.
```

The second sum is the number of nonbases; thus the number of bases is at least $`(s/r)\binom N{r-1}`$.

## Why the extremizer has exactly two outside points

The construction below shows an attainable number at most $`D=2\binom{N-2}{r-1}+\binom{N-2}{r-2}`$. If $`s\ge2r`$, the second general bound is at least $`2\binom N{r-1}>D`$. If $`3\le s<2r`$, the first bound is at least $`3\binom{N-2r+1}{r-1}`$. The ratio of $`\binom{N-2r+1}{r-1}`$ to $`\binom{N-2}{r-1}`$ is at least $`1-(r-1)(2r-3)/(N-r)>3/4`$, by expanding the ratio as a product of $`r-1`$ terms and using $`\prod_i(1-x_i)\ge1-\sum_i x_i`$. Meanwhile

```math
D/\binom{N-2}{r-1}=2+(r-1)/(N-r)<9/4
```

when $`N\ge8r^2`$. Hence no $`s\ge3`$ minimizes the count.

## Exact packing reduction when s=2

Write $`E\setminus H=\{x,y\}`$. An $`r`$-nonbasis outside $`H`$ must include $`x,y`$ and an $`(r-2)`$-set $`B`$ of $`H`$, because the single-outside sets are bases. Its supporting hyperplane meets $`H`$ in at most $`r-2`$ elements and therefore is the nonbasis itself. Distinct such nonbases intersect in at most $`r-2`$, equivalently the packed sets $`B`$ meet in at most $`r-4`$. This proves the claimed lower bound and describes equality.

Conversely, declare as nonbases the $`r`$-sets inside $`H`$ and $`B\cup\{x,y\}`$ for each packed $`B`$. The supporting blocks $`H`$ and $`B\cup\{x,y\}`$ meet pairwise in at most $`r-2`$ points. To check basis exchange for the remaining $`r`$-sets $`S,T`$ and $`e\in S\setminus T`$, suppose every $`S-e+f`$ with $`f\in T\setminus S`$ lies in a supporting block. Their common $`(r-1)`$-set $`S-e`$ forces all these blocks to coincide, and then the block also contains $`T`$, a contradiction. Each $`(r-1)`$-set extends to a basis: at most one block can contain it, so extend outside that block, or anywhere if it lies in none. The matroid is paving and any hyperplane is a supporting block or an $`(r-1)`$-set, so no hyperplane has size $`N-1`$. Thus it is coloopless. Taking a maximum packing realizes equality.

## Rank three for every order, and a fixed-line refinement

For rank $`3`$, simplify the counting with a largest line $`H`$ of size $`h`$ and complement size $`s`$. There are at least $`s\binom h2`$ bases with two points on $`H`$. For each pair off $`H`$, its line meets $`H`$ in at most one point, so there are at least $`\binom s2(h-1)`$ more bases. Hence

```math
b(M)\ge s\binom h2+\binom s2(h-1)=\tfrac12s(h-1)(N-1).
```

For $`h\ge3`$ and $`s\ge2`$, this is at least $`(N-1)(N-3)`$ since $`s(N-s-1)-2(N-3)=(s-2)(h-3)\ge0`$. If $`h=2`$, the matroid is uniform and gives strictly more for $`N\ge5`$. Equality with $`s\ge3`$ would require $`h=3`$, every triple off $`H`$ collinear, and every pair off $`H`$ lying on a line meeting $`H`$. All outside points would lie on a single line of size $`s+1\ge4`$, contradicting maximality of $`H`$. Thus equality requires $`s=2`$ with the line of the two off-line points intersecting $`H`$ in one point, and the construction above gives exactly that unique matroid.

More generally, for prescribed maximum line $`h\ge3`$ with $`s+1\le h`$ and $`s\ge2`$, the same fixed-line bound is sharp: take two lines of sizes $`h`$ and $`s+1`$ meeting at one point, and all other lines of size two. Equality forces this description, by the pair and triple arguments just used.

## Prior work and what is new

[Lowen's answer to the original question](https://mathoverflow.net/a/512226) (MO answer 512226, 2026) gives the sharp bound when coloops are allowed: every rank-$`r`$ paving matroid on $`n`$ elements has at least $`\binom{n-1}{r-1}`$ bases, with equality exactly for $`U_{r-1,n-1}\oplus U_{1,1}`$ (the one-outside-point construction). [Merino–Noble–Ramírez-Ibáñez–Villarroel, *On the structure of the h-vector of a paving matroid*](https://arxiv.org/abs/1008.2031): §3 (Theorem 3.8) bounds $`g(r,n)=\min b(M)-\binom{n-1}{r-1}`$ over coloopless paving matroids from below by $`f(r,n-r)`$; §5 studies $`f`$; §6 notes that $`f`$ is tight for corank 2 and that the coloopless rank-3, 6-element minimum is 15 (here $`(6-1)(6-3)=15`$). They state that tight bounds for paving matroids in general were not found. The converse construction above re-proves, in the special case needed, the classical fact that a family of blocks of size at least $`r-1`$ covering each $`(r-1)`$-set exactly once is the hyperplane set of a rank-$`r`$ paving matroid (Oxley, *Matroid Theory*; quoted as Proposition 4.7 in Merino et al.). The packing number is the constant-weight code number $`P(h,k)=A(h,4,k)`$ (binary words of length $`h`$, weight $`k`$, minimum distance 4), as in the standard correspondence between sparse paving matroids and such codes.

**What is new here:** forcing the two-outside-point form at every fixed rank $`r\ge3`$ once $`N\ge8r^2`$, the exact reduction of the coloopless minimum to $`A(N-2,4,r-2)`$ with the description of all minimizers, and the sharp rank-three bound $`(N-1)(N-3)`$ for all $`N\ge5`$ with its fixed-largest-line refinement. No priority claim is made for the original unrestricted bound or the order-six example.

## Reproducibility

The proof uses no computation and none is bundled.
