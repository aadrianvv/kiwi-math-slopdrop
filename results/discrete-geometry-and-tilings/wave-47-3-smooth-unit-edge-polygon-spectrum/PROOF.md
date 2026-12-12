> **ID:** `Wave 47.3` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2018
> **Target / Source:** [Mellon (2018), MathOverflow 308307 (smooth primitive-edge lattice polygons)](https://mathoverflow.net/q/308307)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/check-smooth-unit-polygons.py`](checks/check-smooth-unit-polygons.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** [Reclassified UP to External] Both primitive-edge spectrum and cyclic prescribed-length questions were explicitly asked in MO 308307 (Mellon, 2018). Credits prior bare disproof (open-math-agents PR #73183) and finite baseline (arXiv:1001.0514). Bundled finite fan certificate replay included.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-47-3.md)

---

# The exact spectrum of smooth unit-edge lattice polygons

**Exact classification follow-up to [Mellon (2018), MathOverflow 308307](https://mathoverflow.net/questions/308307/2-dimensional-smooth-lattice-polytopes-with-minimal-edge-lengths).** A smooth lattice polygon with every edge primitive and with exactly $`k\ge3`$ edges exists if and only if $`k\notin\{5,7,11\}`$. For arbitrary prescribed cyclic positive lattice lengths, a finite family of explicit equality/divisibility tests also decides existence and constructs a polygon on success. Lattice length is one less than the number of lattice points on the edge.

The bare negative answer to the original universal question has already been formalized in [public Lean PR 73183](https://github.com/lefttosolve2/open-math-agents/pull/73183), see [precise statement](https://lefttosolve.com/p/mo-308307), and the original comments already suspected the heptagon obstruction. We do not count their negative answer as new. The contribution asserted here is the complete spectrum, together with the direct criterion at prescribed lengths; the geometric ingredients are classical (see below).

**Source questions (MO 308307, Mellon, August 2018).** "For each integer $`k\geq 3`$, does there exist a full-dimensional, 2-dimensional, smooth lattice polytope $`P`$ with $`k`$ edges, such that each edge contains only two lattice points (i.e. only its vertices)?" and "More generally: if we are given integers $`a_1,\ldots,a_k\geq 2`$, does there exist [such a] $`P`$ with $`k`$ edges, such that for each $`i`$, the $`i`$'th edge of $`P`$ (in cyclical order) contains precisely $`a_i`$ lattice points?" Smooth means that at every vertex the primitive edge directions form a basis of $`\mathbb Z^2`$. The first question is answered by the spectrum $`k\notin\{5,7,11\}`$; the second is answered by a finite decision procedure (lengths $`b_i=a_i-1`$; at most $`k\cdot 4\,\mathrm{Cat}`$-many divisibility tests, see below), not by a closed-form criterion.

## Primitive directions and an explicit finite criterion

Use the primitive counterclockwise tangent vectors $`v_1,\ldots,v_k`$ to the edges. Smoothness is precisely that each adjacent determinant is one. The directions are a complete cyclic unimodular fan, and prescribed lattice lengths $`b_i\ge1`$ close exactly when $`\sum b_i v_i=0`$. Conversely, such a closed list of positive multiples of the rays of a complete cyclic fan traces a strictly convex polygon: relative to the line of edge $`i`$, determinants of the successive edge movements with $`v_i`$ first have nonnegative signs and then nonpositive signs. The first movement after edge $`i`$ is strictly positive and the final one strictly negative; since the net sum is zero, all nonincident vertices lie strictly on the left. The edge lengths and smoothness then follow directly.

By the classical classification of complete smooth two-dimensional fans, for $`k=3`$ there is only the unimodular projective-plane fan, so the lengths must all agree. For $`k\ge4`$, every fan is an integral image of a refinement of a Hirzebruch fan, with rays, in cyclic order,

```math
(1,0),\quad(0,1),\quad(-1,a),\quad(0,-1),\qquad a\in\mathbb Z.
```

Every such refinement is built by inserting the sum of neighboring rays. See [Bogart et al., the classification preceding Lemma 24](https://arxiv.org/pdf/1010.3887) and [Lorenz, §3](https://arxiv.org/pdf/1001.0514). One may normalize by an orientation-preserving map: if a map reverses orientation, reflect the standard fan in its vertical axis, which returns the same Hirzebruch ray set after the shear $`(x,y)\mapsto(x,y-ax)`$, with the cyclic order read counterclockwise.

Write each ray $`(x,y+az)`$ as the triple $`(x,y,z)`$. The four initial triples are $`(1,0,0),(0,1,0),(-1,0,1),(0,-1,0)`$, and a subdivision adds triples componentwise. For each of the finite $`k-4`$-insertion templates, and each cyclic placement of the weights, let $`X,Y,Z`$ denote the three weighted coordinate sums. Then the exact feasibility test is

```math
X=0\quad\text{and}\quad Z\mid Y .
```

Indeed, $`Z>0`$ (the base third ray has positive $`z`$ and none ever has negative $`z`$), so $`a=-Y/Z`$ is forced. Conversely every such $`a`$, even negative, makes a complete smooth fan with the prescribed lengths. This gives a witness by partial sums and a finite rejection certificate. For example, with four edges and after a cyclic rotation, the first and third lengths must agree and that length must divide the difference of the other two. Lorenz already reconstructs a polygon from a fixed fan and its lengths; this criterion eliminates the unknown fan parameter in one divisibility test per discrete template.

## Positive unit cases

The standard unit triangle and square give 3 and 4. Whenever a closed smooth list contains opposite cones $`(u,v)`$ and $`(-u,-v)`$, insert the rays $`u+v`$ and $`-u-v`$ in them. The result remains smooth and closed; opposite subcone pairs remain available to iterate. Starting from the square realizes every even $`k\ge4`$.

For 9, use the cyclic directions

```math
(1,0),(0,1),(-1,2),(-2,3),(-1,1),(0,-1),(1,-3),(1,-2),(1,-1).
```

Their sum vanishes and each cyclic adjacent determinant is one. For 13 use

```math
(1,0),(0,1),(-1,4),(-1,3),(-2,5),(-1,2),(-1,1),(0,-1),
(1,-5),(1,-4),(1,-3),(1,-2),(1,-1).
```

The same checks hold. This list contains the opposite pair of cones with rays $`((-1,4),(-1,3))`$ and $`((1,-4),(1,-3))`$, so iteration realizes every odd $`k\ge13`$.

## Exact certificate for the three exceptions

> **Reproducible replay:** Run `python checks/check-smooth-unit-polygons.py` from this entry directory (bundled in [`checks/check-smooth-unit-polygons.py`](checks/check-smooth-unit-polygons.py)).

For a single unimodular cone, let $`W_s`$ list the possible $`s`$ inserted ray coordinates relative to the bounding rays (excluding the bounding rays). $`W_0`$ consists of the empty list. For $`s>0`$ the first insertion is $`(1,1)`$. Subdivide its two adjacent cones using lists from $`W_i,W_{s-1-i}`$ for $`0\le i<s`$. Apply $`(u,v)\mapsto(u+v,v)`$ on the first list, and $`(u,v)\mapsto(u,u+v)`$ on the second, inserting $`(1,1)`$ between them. The displayed recursion enumerates every possibility, uniquely, by the first inserted ray of each cone. Apply it independently to the four base cones, with total size $`k-4`$. Then sum the resulting triples with weight one and test $`X=0`$ and $`Z\mid Y`$. The replay uses integer arithmetic:

| $`k`$ | templates | $`X=0`$ | $`X=0`$ and $`Z\mid Y`$ |
|---:|---:|---:|---:|
| 5 | 4 | 0 | 0 |
| 7 | 48 | 0 | 0 |
| 11 | 7072 | 84 | 0 |

For a count cross-check, $`W_s`$ has Catalan size and the template total is $`[t^{k-4}]C(t)^4`$. In particular the 11-edge computation is exhaustive over all possible integer fan parameters, not a bounded coordinate search. The core replay also computes the exact rows at 9 and 13, and checks constructive witnesses against convexity and smoothness.

## Reproducibility

`python3 checks/check-smooth-unit-polygons.py` (run from this entry directory; standard library only; about 0.5 s) prints

```
k=5, fan templates=4, x-balanced=0, closed=0
k=7, fan templates=48, x-balanced=0, closed=0
k=11, fan templates=7072, x-balanced=84, closed=0
k=9, fan templates=572, x-balanced=16, closed=16
k=13, fan templates=90440, x-balanced=800, closed=120
90 paired-insertion constructions and weighted polygon geometry checks passed.
```

Role: THEOREM-CRITICAL for the exclusion of $`k=5,7,11`$ (the enumeration of all $`[t^{k-4}]C(t)^4`$ templates with exact integer arithmetic, its count asserted against the Catalan formula); the constructions for 9, 13 and the paired insertions, and the weighted examples, are SANITY checks of statements also verified by hand.

## Prior work and what is new

- Classification of complete smooth two-dimensional fans (Oda; as used in Bogart et al., arXiv:1010.3887, items (1)–(2) before Lemma 24, and Lorenz, arXiv:1001.0514, §3, "Theorem (Tadao Oda)"): every such fan other than that of $`\mathbb P^2`$ is, up to $`GL_2(\mathbb Z)`$, obtained from a Hirzebruch fan by successive stellar subdivisions. This and the edge-length/closure description of smooth polygons are classical; Lorenz also reconstructs a polygon from a fan and its edge lengths.
- The negative answer to the first question ("not every $`k`$") was suspected in the MO comments (Dall, 2018: no heptagon in Lorenz's list of smooth polygons with at most 12 lattice points) and proved with a Lean-checked proof by an AI agent on Left to Solve (2026-11-29; status there: proof accepted, statement under review).
- **What is new here:** the exact spectrum ($`k\notin\{5,7,11\}`$, with the exhaustive 11-gon exclusion and the constructions for 9, 13 and all larger odd $`k`$), and the one-divisibility-test-per-template decision procedure for prescribed lengths.

### Scope and prior checks

- [Lorenz](https://arxiv.org/abs/1001.0514) and [Bogart et al.](https://arxiv.org/abs/1010.3887) give the fan machinery and lists bounded by *total* lattice points; this is not a classification by the number of primitive edges, since interior lattice points can be arbitrarily numerous as that edge number grows.
- [Lean statement and prior result](https://lefttosolve.com/p/mo-308307) only negate existence for all $`k`$; they do not state the full spectrum or the weighted test.
- The exact source ID, author and scope returned no earlier wave hit. Targeted textual and public formal-repository searches did not locate the complete spectrum or this single-divisibility weighted criterion. Priority is not independently certified.
