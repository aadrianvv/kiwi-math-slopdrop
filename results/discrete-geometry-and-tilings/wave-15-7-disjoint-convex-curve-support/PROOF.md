> **ID:** `Wave 15.7` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2025
> **Target / Source:** [Eppstein, CCCG 2025 open-problems session Q5](https://cccg-wads-2025.eecs.yorku.ca/CCCG_2025_Open_Problems.pdf#page=4)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_disjoint_convex_curves.py`](checks/replay_disjoint_convex_curves.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Answers CCCG 2025 Q5 (pairwise disjoint convex curves) negatively for every fixed k; the non-Hamiltonian line–face obstruction and its recursive amplification are prior (Grünbaum–Walther 1973; Cano–Tóth–Urrutia; Chaplick et al. 2020; Eppstein 2021). The version with possibly intersecting curves (Eppstein, GD 2025) is not settled.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.25036636](https://doi.org/10.5281/zenodo.25036636)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-15-7.md)

---

# No constant number of disjoint convex curves suffices for planar drawings

**Exact target.** David Eppstein, Question 5 in the *Open Problems from CCCG 2025*, https://cccg-wads-2025.eecs.yorku.ca/CCCG_2025_Open_Problems.pdf#page=4 . Must every planar graph have a crossing-free straight-line drawing supported on a bounded number of pairwise disjoint convex curves? **No.** Open or closed convex curves are permitted, where a curve is a connected portion of the boundary of a convex set. The curves and the drawing may depend on the input graph. This does not settle the version with intersecting curves.

## Statement

**Source question (verbatim).** Question 5 of *Open Problems from CCCG 2025*
(H. Akitaya, S. Kamali and S.-M. Seyed-Javadi, eds., open problem session of CCCG 2025,
Toronto, problem "Shapes of Vertex Sets of Planar Graphs" presented by D. Eppstein; PDF
page 4): "Does there exist a constant $`k`$ such that every planar graph admits a
straight-line plane drawing in which all vertices lie on the union of $`k`$ pairwise
disjoint convex curves?"

**Conventions.** A *convex curve* is a connected subset of the boundary of a convex set
in the plane (the definition used in Eppstein, *Stabbing faces by a convex curve*,
[arXiv:2508.17549](https://arxiv.org/abs/2508.17549), §1, without his smoothness
assumption); it may be closed (the whole boundary of a compact convex set), an arc,
unbounded, or contain segments. A *straight-line plane drawing* maps vertices to distinct
points and edges to segments meeting only at common endpoints. A drawing is *supported*
on curves $`\gamma_1,\dots,\gamma_k`$ if every vertex lies on $`\gamma_1\cup\dots\cup\gamma_k`$.

**Theorem.** For every integer k>=1, a simple maximal planar graph on at most O(k^D) vertices has no such drawing on k pairwise disjoint convex curves, where D=1+6 log(45)/log(45/44). No smoothness or strict convexity is required.

## 1. Cutting disjoint arcs into regions with nested hulls

Fix a finite point set on the k supporting curves. On each nonclosed curve retain a compact subarc containing its finitely many assigned points. Its convex hull K_i is compact and its boundary is that arc A_i plus its single closing chord. On an entire closed convex curve use the closed curve and no chord. If a retained arc is collinear or reduced to a point, add a containing line to the construction below and discard the arc from the list of hulls. Write L_0 for the lines of the closing chords and these containing lines. In particular A_i remains pairwise disjoint, and has not acquired its closing chord as part of A_i.

For each pair K_i,K_j whose intersection S has interior, take

```math
I=\partial K_i\cap\partial K_j.
```

Every point of I is on a closing chord of at least one of the hulls, since otherwise it is on both disjoint arcs. Along either closing chord, the points on the other hull's boundary form at most two singletons or one segment (possibly empty or degenerate). (If the chord meets the interior of the other hull it meets that hull's boundary in at most two points; otherwise its intersection with the other hull is convex, a point or a segment.) Thus I is the union of at most four points or closed segments, lying on the boundary of S. Add the lines through every distinct pair of endpoints of its components (a singleton serves as its own endpoint). This uses O(1) lines per pair.

**Claim.** In an open cell U of this O(k^2)-line arrangement, the relative convex sets K_i∩U are pairwise nested or have disjoint interiors. If two interiors intersect but neither set contains the other, there is a point of $`\partial K_i\cap\mathrm{int}K_j\cap U`$, and also one of $`\partial K_j\cap\mathrm{int}K_i\cap U`$. Indeed, join a common interior point $`z\in\mathrm{int}K_i\cap\mathrm{int}K_j\cap U`$ to a point $`y`$ of one set (say $`K_i\cap U`$) outside the other; the segment stays in the convex cell $`U`$, and the last point of $`K_j`$ on it lies on $`\partial K_j`$, differs from $`y`$, and so is in the interior of $`K_i`$, by convexity (all points of a segment from an interior point to a point of a closed convex set, except possibly the far endpoint, are interior). Both points belong to $`\partial S\setminus I`$. Each component of $`\partial S\setminus I`$ lies on exactly one of the two boundaries (since $`\partial S\setminus I`$ is the disjoint union of the relatively open sets $`\partial S\cap\mathrm{int}K_j\subseteq\partial K_i`$ and $`\partial S\cap\mathrm{int}K_i\subseteq\partial K_j`$), so the two points lie in distinct components. This requires at least two components of the common-boundary set I. The endpoints a,b of the boundary arc component containing the first point are distinct points of I, included above. On the boundary of a compact convex planar region, the two open arcs between a and b are on opposite closed sides of the line ab, with the possible exception of an arc lying entirely on ab when ab is supporting. In that case the line itself contains that arc and the other arc lies on one side. Either way, two points off ab in distinct components (one in the chosen arc, one in its complement) cannot be in the same open cell; and neither point can lie on ab, because points of an open cell lie on no arrangement line. This proves the claim. The case S with empty interior is immediate.

For each open cell U and each pair of clipped sets with disjoint interiors that are both nonempty, use a separating line for their interiors. Any nonempty clipped set has interior, since its original full-dimensional hull meets the open set U. Convex separation applies to the two interiors, and each set lies in the corresponding closed half-plane as it is contained in the closure of its interior. Add these lines to the arrangement all at once. There are O(k^4) open cells of the first arrangement, so the total number L of lines is O(k^6). In any open cell V of the refined arrangement, all nonempty K_i∩V form a chain under inclusion: a nested pair remains nested, and a separated pair cannot both meet V. All supported points in V lie on original hull boundaries of this chain, and none on a discarded collinear curve.

**Consequence.** In an open cell there cannot be k+1 vertex-disjoint strictly nested triangular cycles of the supported drawing, all of their vertices in that cell. At the outermost triangle take the largest clipped hull in the chain that has any of its three vertices; it contains the whole triangle, by convexity. Every point strictly inside the triangle is interior to that original hull. Hence it cannot be on its boundary, or belong to any larger hull's boundary, since an open disk about the point within the cell fits inside all those hulls. All subsequent triangle vertices must lie on boundaries strictly below the chosen hull in the chain. This can happen at most k times. Ties of identical clipped hulls can be treated as one level.

## 2. A planar configuration defeats the line cuts and the remaining nested hulls

Use the planar dual of Tutte's 46-vertex non-Hamiltonian cubic polyhedral graph, with one triangular face designated outer. Call the resulting triangulated disk H and let f=45 be its number of bounded triangular faces. Tutte's original source is https://doi.org/10.1112/jlms/s1-21.2.98 . The use of a non-Hamiltonian dual to force a line to miss a face is known; see the prior discussion below.

A line misses the **open interior** of at least one of the f bounded faces in every straight-line drawing with that outer triangular face. Otherwise perturb it slightly to preserve all open intersections and avoid vertices; it visits each bounded triangle in a single interval by convexity. Including the outside face, the order in which it visits faces from entry to exit is a Hamiltonian cycle in the dual, impossible. In particular a line can meet at most f−1 interiors. This argument concerns a line and does not apply to a convex arc, which can revisit a triangular face.

Take a planar K4 as a base triangulation. Replace each of its four faces on the sphere with H, gluing its exterior boundary to the triangular face, and repeat for d levels within all four patches. The resulting graph is simple and maximal planar, so its plane embeddings agree on the sphere up to homeomorphism and reflection (Whitney's theorem). In every straight-line embedding at least one of the four original patches is bounded, and its constituent triangulations sit geometrically inside their respective outer triangles. It has f^d leaf triangles. A line intersects interiors of at most (f−1)^d of them, by induction: any leaf hit forces an interior hit of each of its ancestors.

Before drawing, insert k+1 vertex-disjoint nested triangles inside each final leaf, and triangulate the annuli and innermost face. Each insertion uses three new vertices, and an annulus between two triangular cycles can be triangulated with a diagonal in each of the three quadrilateral bands. The graph remains simple and maximal planar; all the inserted triangular cycles inside a bounded patch are strictly nested irrespective of the geometric drawing.

Choose d minimal with f^d>L_*(f−1)^d, with L_* a uniform bound of the form Ck^6 on the number of lines produced from any k supporting curves. If a supported drawing existed, apply Section 1 to it. In a bounded patch at least one leaf has its open interior missed by all those lines. Its open interior is convex and connected, hence lies in one open cell. All k+1 inserted nested cycles within it contradict the last paragraph of Section 1.

The number of vertices is O(k f^d), and minimality of d gives $`f^d=O(k^{6\log f/\log(f/(f-1))})`$, proving the estimate. The key distinction from a mere line-support lower bound is the conversion of a disjoint-convex-curve support into line-cut cells within which only nested hull layers remain.

## 3. Prior work and what is new

- **Source of the question.** Eppstein, *Forbidden Configurations in Discrete Geometry*
  (CUP 2018), Open Problem 16.14 (do $`O(1)`$ convex curves support all $`n`$-vertex planar
  graphs?), and Eppstein, *Stabbing Faces By a Convex Curve*, GD 2025, LIPIcs 357,
  29:1–29:8 ([arXiv:2508.17549](https://arxiv.org/abs/2508.17549)), whose concluding
  section asks whether a constant $`k`$ of convex curves (not required to be disjoint)
  suffices. That paper proves that a single smooth convex curve can cross every face of a
  suitable drawing, which rules out the face-stabbing route for intersecting curves.
  CCCG 2025 Q5 adds the requirement that the curves be pairwise disjoint; only that
  version is answered here. The proof depends on disjointness, does not show that a convex
  curve must miss a face, and does not resolve the intersecting-curve version.
- **Line obstruction and amplification (prior).** That a line meets the faces of a drawn
  triangulation in an order forming a simple cycle of the dual, so a non-Hamiltonian dual
  forces a missed face, is Observation 1 of J. Cano, C. D. Tóth and J. Urrutia,
  *Upper bound constructions for untangling planar geometric graphs*
  ([PDF](https://www.matem.unam.mx/~urrutia/online_papers/untangling.pdf), opened). The
  recursive replacement that makes a line meet only an $`(f-1)^d/f^d`$ fraction of faces
  goes back to Grünbaum–Walther's shortness exponents (J. Combin. Theory A 14 (1973),
  cited for exactly this purpose in Eppstein 2025, §2), and lower bounds for drawings on
  few lines are in Chaplick, Fleszar, Lipp, Ravsky, Verbitsky and Wolff (J. Comput. Geom.
  11 (2020)) and Eppstein, *Cubic planar graphs that cannot be drawn on few lines*
  ([arXiv:1903.05256](https://arxiv.org/abs/1903.05256); JoCG 12 (2021)). Tutte's graph:
  W. T. Tutte, J. London Math. Soc. 21 (1946) 98–101,
  <https://doi.org/10.1112/jlms/s1-21.2.98>. None of this is claimed as new.
- **What is new here.** The reduction of Section 1: $`O(k^6)`$ lines cut the plane into
  open cells in which the convex hulls of the $`k`$ disjoint supporting arcs form a chain,
  so a cell contains at most $`k`$ strictly nested triangles; combined with the line
  obstruction this answers Q5 negatively, with an explicit polynomial size bound
  $`O(k^D)`$. Searches by the conference question, Eppstein's titles and the phrase
  "pairwise disjoint convex curves" (web, arXiv listings, Dec 2026) found no resolution;
  this is a negative search result, not a priority certificate.

- **Zenodo record** (added in the verification campaign, 11 December 2026). The same theorem is stated in Z. He, *Disjoint convex curves cannot support all planar graphs*, Zenodo [10.5281/zenodo.25036636](https://doi.org/10.5281/zenodo.25036636) (record created 10 December 2026), Theorem 1: for every $`k`$ a simple triangulation with $`O((k+1)^c)`$ vertices has no straight-line plane drawing with all vertices on $`k`$ pairwise disjoint convex curves. The record uses the same scheme (close each arc by a chord, cut the plane by lines into cells in which the convex bodies are nested, force $`k+1`$ nested triangles into one cell with Tutte's graph and recursive replacement), with $`k+43\binom k2`$ lines instead of $`O(k^6)`$, so its exponent $`c=1+2\log45/\log(45/44)`$ is smaller than $`D`$ here.

## 4. Reproducibility

The proof uses no computation. [`checks/replay_disjoint_convex_curves.py`](checks/replay_disjoint_convex_curves.py)
is **SANITY-ONLY**: on random pairs of integer convex polygons it designates one edge of
each as the "closing chord", keeps the pairs in which every boundary crossing involves a
chord (so the remaining arcs are disjoint), builds the two chord lines and all lines
through pairs of crossing points, and checks in exact rational arithmetic that no open cell
contains both a piece of $`\partial K_i`$ inside $`K_j`$ and a piece of $`\partial K_j`$
inside $`K_i`$ — the key step of the Claim. It only samples transversal configurations
(degenerate touchings are skipped). Command and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).
