> **ID:** `Wave 45.7` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2026
> **Target / Source:** [MathOverflow 512112](https://mathoverflow.net/q/512112)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-cube-diagonal-concurrence.py`](checks/check-cube-diagonal-concurrence.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Convex (genuine cubical) realizations only; the question's general projective model is not treated. Both displayed MO questions (n spanning diagonals force; fewer than n never force) are answered, by the same tilt construction, in Z. He, Zenodo 10.5281/zenodo.25026090 (9 Dec 2026), Theorems 2–3, which also treats the literal projective model; this entry's addition is the exact label-rank criterion for prescriptions of any size.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.25026090](https://doi.org/10.5281/zenodo.25026090)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (prior work: the MO question is answered in He's Zenodo note of 9 Dec 2026; criterion for arbitrary prescriptions is the addition) — [report](../../../review/reports/wave-45-7.md)

---

# Which long diagonals force concurrence in a projective cube?

**Answer to [MO512112](https://mathoverflow.net/questions/512112/) (2026).** In a nondegenerate convex realization of the combinatorial $`n`$-cube, for $`n\ge3`$, the sharp threshold is $`n`$ suitably chosen concurrent long diagonals. More precisely, label a diagonal by its pair of opposite sign vectors in $`\{\pm1\}^n`$. A prescribed collection of at least two distinct diagonals forces concurrence of all the long diagonals **if and only if its sign vectors span $`\mathbb R^n`$**. In particular:
* Any $`n`$ independent concurrent directions force all the others; their independence can be checked on the combinatorial labels alone.
* No choice of fewer than $`n`$ diagonals forces concurrence. Even prescribing $`n`$ does not suffice if they are chosen with dependent labels. In dimension 4 the four representatives with both first and second signs positive furnish an example.
* The theorem is about genuine cubical realizations, not coinciding facets or collapsed vertices. For $`n=2`$ both diagonals of any convex quadrilateral already intersect; $`n=1`$ is trivial.

**Source and scope.** [MO 512112](https://mathoverflow.net/q/512112) (user 424, 8 June 2026; no answers as of 11 Dec 2026) asks, for *projective realizations* (points $`V_\epsilon\in\mathbf P^n`$ whose coordinate facets lie in hyperplanes), whether $`n`$ concurrent long diagonals with independent directions force all $`2^{n-1}`$ to concur, and whether fewer than $`n`$ never force it, and asks for references. The theorem above is proved for nondegenerate **convex** combinatorial $`n`$-cubes (convexity supplies an interior common point and local uniqueness of each vertex as the intersection of its $`n`$ facet hyperplanes); realizations that are only projective incidence configurations are not covered here (for them the answer differs: see He, Theorem 6, cited below).

## Facet equations and the concurrence subspace

Let $`O=[o]`$ be a point not on any facet hyperplane. Each pair of opposite facets has linear equations $`L_i^\pm=0`$ in homogeneous coordinates, normalized by $`L_i^\pm(o)=1`$. Put

```math
S_i=L_i^++L_i^-,\quad
W=\bigcap_i\ker(S_i-S_1),\quad
\phi=S_1/2,\quad D_i=(L_i^+-L_i^-)/2.
```

The projective subspace $`\mathbf P(W)`$ contains $`O`$. For any label $`s`$, its long diagonal goes through $`O`$ if and only if one (equivalently, both) of its ends belongs to $`\mathbf P(W)`$.

For necessity, if the two ends lie on a line with $`O`$, pick homogeneous representatives $`u=\alpha o+d`$, $`v=\beta o+d`$ with the same $`d`$ independent from $`o`$. The facet incidences give $`L_i^{s_i}(d)=-\alpha`$ and $`L_i^{-s_i}(d)=-\beta`$, so all $`S_i(d)`$ coincide. For sufficiency, on $`W`$ define the linear reflection

```math
R(x)=S_1(x)o-x.
```

It is an involution since $`S_1(o)=2`$. On $`W`$ it satisfies $`L_i^\pm(Rx)=L_i^{\mp}(x)`$. Thus if $`x`$ represents a vertex $`V_s`$ in $`\mathbf P(W)`$, $`R(x)`$ lies on precisely the opposite incident facet hyperplanes and represents $`V_{-s}`$, since those $`n`$ facets uniquely meet at that vertex in a nondegenerate cube. The opposite vertices are distinct, and the line they span contains $`O`$.

For convex cubes, the normalization is available automatically if at least two distinct long diagonal lines meet in a point $`O`$. In the plane of the lines consider their four endpoints. Every pair of endpoints other than the two antipodal pairs shares a supporting facet that contains neither of the other points. Hence these four pairs are the four edges of the convex quadrilateral of endpoints, so the two lines meet internally along the diagonals. The interior of an antipodal segment is strictly on the inner side of every facet (each facet contains just one endpoint). Thus $`O`$ is interior to the whole cube.

## The rank of the directions is combinatorial

Use $`W_0=W\cap\ker\phi`$ as the vector space of directions in $`\mathbf P(W)`$ through $`O`$, and the linear map $`D:W_0\to\mathbb R^n`$ with coordinates $`D_i`$. It is injective: a vector in its kernel has $`L_i^\pm=0`$ for every facet. Those facet forms have zero common vector kernel, since the incident forms at any vertex cut out exactly its line, and an opposite facet form is nonzero there.

For a concurrent diagonal with label $`s`$, normalize an endpoint representative $`v\in W`$ so $`\phi(v)=1`$. This is permitted: $`\phi(v)=0`$ would make both opposite facet equations vanish for every pair because the incident one vanishes. Then $`v-o\in W_0`$ is a direction and

```math
D_i(v-o)=-s_i
\qquad(1\le i\le n).
```

Consequently the rank of the concurrent directions equals the rank of the sign labels, with either orientation of each label giving the same rank. If the labels span $`\mathbb R^n`$ then $`W_0`$ has dimension $`n`$, $`W`$ is the full homogeneous space, and all diagonal lines pass through $`O`$. When this happens the reflection is affine negation in the chart $`\phi=1`$. The cube in that chart is a parallelotope, since all opposite facet normals are negatives of one another; the chart contains the entire compact cube because its two nonnegative opposite facet forms do not vanish simultaneously. This recovers the classical all-diagonal projective-cube characterization, rather than claiming it as new.

## Every deficient prescription has an explicit counterexample

Start with $`[-1,1]^n`$ centered at 0. Suppose the prescribed sign directions span a proper subspace. If there are fewer than two prescribed diagonals, add labels until there are two; for $`n\ge3`$ their span is still proper. Let $`\ell:\mathbb R^n\to\mathbb R`$ be a nonzero linear form annihilating the span. Keep all facets except the first opposite pair, which becomes

```math
\pm x_1+\tau \ell(x)\le 1
```

for a sufficiently small nonzero real $`\tau`$. On each fixed $`x'=(x_2,\ldots,x_n)\in[-1,1]^{n-1}`$, these inequalities determine a nonempty interval in $`x_1`$ with positive width, because the two coefficients of $`x_1`$ have opposite signs and $`1-\tau \ell(0,x')>0`$. Its two endpoints are affine functions of $`x'`$; the face lattice is the cube (a face either fixes an endpoint on all fibers in a face of the base cube, or includes both endpoints on those fibers).

The sign vertices annihilated by $`\ell`$ stay fixed, so the prescribed diagonals still meet at 0. In fact that is exactly the label test for a new diagonal to pass through 0. If $`\ell(x)=c x_1+\ell_0(x')`$, at the vertices of labels $`(s,x')`$ and $`(-s,-x')`$ the first coordinate values are

```math
\frac{1-\tau\ell_0(x')}{s+\tau c},\qquad
\frac{1+\tau\ell_0(x')}{-s+\tau c}.
```

The other coordinates are opposite nonzero vectors, so collinearity with zero requires these first coordinates to sum to zero. After multiplying denominators the numerator is $`2\tau(c+s\ell_0(x'))=2\tau s\ell(s,x')`$. A nonzero form cannot annihilate all sign vectors. Since two preserved distinct diagonals identify the only possible common point, not all diagonals are concurrent. Choosing $`\ell`$ generically in the annihilator also realizes *precisely* the sign-label closure of the prescribed span as the diagonals through 0 (the excluded choices are finitely many proper hyperplanes within that annihilator).

## Prior work and what is new

- **Same answer to the MO question.** Z. He, *Three concurrence thresholds for projective cube diagonals*, Zenodo, doi:10.5281/zenodo.25026090 (9 Dec 2026): Theorem 2 ($`n\ge3`$ selected diagonals through $`O`$ whose lines span $`\mathbf{RP}^n`$ force all, given local uniqueness at one endpoint, automatic for convex cubes), Theorem 3 (every prescribed set of $`k<n`$ labels admits a convex counterexample, by the same one-facet tilt $`x_1\le1+\delta L`$ as here), Theorem 5 (sharp universal count $`2^{n-2}+1`$ for convex cubes without independence) and Theorem 6 (only $`2^{n-1}`$ in the literal projective incidence model). He does not identify the geometric rank of the concurrent directions with the rank of the sign labels and treats only prescriptions of size $`<n`$ and one explicit family of size $`2^{n-2}`$.
- **What this entry adds.** The exact criterion for an arbitrary prescription in a convex cube: forcing iff the sign labels span $`\mathbb R^n`$, via the map $`D`$ that turns concurrent directions into their labels, together with a counterexample for every rank-deficient prescription of any size (realizing exactly the label closure of its span). He's Theorems 3 and 5 for convex cubes follow from it (fewer than $`n`$ labels never span; a linear hyperplane contains at most $`2^{n-2}`$ labels).
- **Classical background.** Full concurrence of all long diagonals characterizes projective images of cubes among convex combinatorial cubes (attributed by Melikhov's draft *Topology of Metric Spaces*, §12.H, to Grünbaum, *Convex Polytopes*, Exercise 4.28, according to He's note; not checked in this review). The three-dimensional case of the theorem answers McConnell's 1993 problem (any three of the four body diagonals have independent labels).

## Reproducibility

`python3 checks/check-cube-diagonal-concurrence.py` (exact rationals, standard library, about 7–11 s) tests the counterexample construction: exhaustively for every rank-deficient prescription in $`n=3,4,5`$ and on 60 random prescriptions of size $`<n`$ in each of $`n=6,\dots,9`$, checking that exactly the predicted diagonals pass through 0. Expected output lines: `3 11 …`, `4 105 …`, `5 3877 exhaustive deficient prescriptions`, then `6 60`, …, `9 60 additional exact rational prescriptions`. The proof does not depend on it (`computation_role: SANITY-ONLY`).

## Earlier prior-work note (original wording)

[Mark McConnell, 1993, archived by Eppstein](https://ics.uci.edu/~eppstein/junkyard/cube-diags.html) asked the three-dimensional implication, and [Melikhov, §12.17](https://www.researchgate.net/publication/365476532_Topology_of_Metric_Spaces) records the classical characterization using concurrence of all long diagonals and gives a different local 3-face criterion. Neither is the prescribed-subset rank criterion or the lower construction for every deficient subset. Searches for the exact question, the sign-rank formulation, and indexed public formal repositories did not locate a matching solution. The contributions claimed here are the exact forcing criterion and explicit counterexample for every deficient prescription, under the stated nondegeneracy.
