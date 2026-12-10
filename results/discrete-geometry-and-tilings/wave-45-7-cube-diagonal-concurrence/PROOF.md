> **ID:** `Wave 45.7` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2026
> **Target / Source:** [MathOverflow 512112](https://mathoverflow.net/q/512112)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-cube-diagonal-concurrence.py`](checks/check-cube-diagonal-concurrence.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Which long diagonals force concurrence in a projective cube?

**Answer to [MO512112](https://mathoverflow.net/questions/512112/) (2026).** In a nondegenerate convex realization of the combinatorial $`n`$-cube, for $`n\ge3`$, the sharp threshold is $`n`$ suitably chosen concurrent long diagonals. More precisely, label a diagonal by its pair of opposite sign vectors in $`\{\pm1\}^n`$. A prescribed collection of at least two distinct diagonals forces concurrence of all the long diagonals **if and only if its sign vectors span $`\mathbb R^n`$**. In particular:
* Any $`n`$ independent concurrent directions force all the others; their independence can be checked on the combinatorial labels alone.
* No choice of fewer than $`n`$ diagonals forces concurrence. Even prescribing $`n`$ does not suffice if they are chosen with dependent labels. In dimension 4 the four representatives with both first and second signs positive furnish an example.
* The theorem is about genuine cubical realizations, not coinciding facets or collapsed vertices. For $`n=2`$ both diagonals of any convex quadrilateral already intersect; $`n=1`$ is trivial.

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

## Prior and scope

[Mark McConnell, 1993, archived by Eppstein](https://ics.uci.edu/~eppstein/junkyard/cube-diags.html) asked the three-dimensional implication, and [Melikhov, §12.17](https://www.researchgate.net/publication/365476532_Topology_of_Metric_Spaces) records the classical characterization using concurrence of all long diagonals and gives a different local 3-face criterion. Neither is the prescribed-subset rank criterion or the lower construction for every deficient subset. Searches for the exact question, the sign-rank formulation, and indexed public formal repositories did not locate a matching solution. The contributions claimed here are the exact forcing criterion and explicit counterexample for every deficient prescription, under the stated nondegeneracy.
