> **ID:** `Wave 52.7` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Discrete geometry and tilings · **Source Year:** 2021
> **Target / Source:** [Kagey (2021), Polytopes in the grid / Problem 66](https://peterkagey.com/blog/2021/04/polytopes-in-the-grid/)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_double_pyramids.py`](checks/check_double_pyramids.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Kagey (Apr 5, 2021) for the triangle-grid bijection to 4-element subsets; retained scope is the unified square/hexagon extension and centered companion.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-52-7.md)

---

# Lattice polygons as lattice points in double pyramids

## Problem and answer

[Peter Kagey's Problem 66](https://peterkagey.com/problems/066/) asks for a combinatorial explanation of the common four-dimensional pattern in the counts of equilateral triangles in triangular grids, squares in square grids, and regular hexagons in centered hexagonal grids. The same source separately asks for triangles in the centered triangular-number grid. We give one direct weight-preserving four-coordinate bijection for all three main counts. It identifies the corresponding four-dimensional polytopes as *two successive lattice pyramids* over the triangle, square or hexagon respectively. We also obtain the explicit count for the centered triangular grid in the related question.

Normalize the ambient geometric radius or width to N integer lattice steps, so grids stated as n points per side have N=n−1. In two lattice coordinates let the unit triangle, square and hexagon be

```math
\begin{aligned} T &: x,y\ge 0,\; x+y\le 1;\\ S &: 0\le x,y\le 1;\\ H &: \max(|x|,|y|,|x+y|)\le 1. \end{aligned}
```

For a base polygon P, define

```math
J(P) = \mathrm{conv}\bigl((P,0,0),\,(0,0,1,0),\,(0,0,0,1)\bigr).
```

This is the join with a segment, equivalently two successive lattice pyramids. We exhibit a bijection from the small regular polygons in the lattice of NP to the lattice points of (N−1)J(P), for each of the three choices. Its four coordinates are a translation anchor (x,y) and orientation-scale data (a−1,b).

## The common bijection

In all three cases, the shape has a unique normal form with parameters a≥1,b≥0. Write k=a+b. The available anchors are exactly the lattice points of (N−k)P.

- **Triangle.** Use the three barycentric lattice coordinates of the vertices, with sum N. For each coordinate subtract its minimum over the three vertices, giving a triple of translation components t_0,t_1,t_2≥0. The transformed vertices have coordinate sum k=N−Σt_i and each coordinate has minimum zero. Rotation of an equilateral triangle through 120° about its own center cyclically permutes the three barycentric linear functionals on differences from that center. Thus their minima relative to the center are equal; since the normalized minima are all zero, the center has equal coordinate values. The normalized vertices therefore are the three cyclic shifts of one triple (a,b,0) with a≥1,b≥0. The representative is unique, even when two coordinates are zero. Conversely any such triple gives that orbit of three distinct vertices, an equilateral triangle, and any translation triple t of sum N−k is permitted. Drop one coordinate of t to get the anchor in (N−k)T.
- **Square.** Of the four counterclockwise directed boundary vectors choose the unique vector (a,b) in the sector a>0,b≥0. From the tail the other displacements are its 90° rotation (-b,a) and their sum. The two coordinate ranges both have width k, so the normalized bounding-box corner can be any grid point in (N−k)S and uniquely determines the translation.
- **Hexagon.** In the 60° basis 1,ζ=exp(iπ/3), the center is a lattice point: one adjacent vertex difference is (ζ−1) times a center-to-vertex radius vector, and ζ−1=ζ² is a lattice unit. Of six radius vectors choose the unique a+bζ in the half-open fundamental sector a>0,b≥0. Rotation multiplies by ζ and sends coordinate pair (x,y) to (-y,x+y), cyclically permuting the absolute values of x,y,x+y. Every one of these three signed linear forms thus ranges from -k to k on the six normalized vertices. Consequently the hexagon fits exactly for centers in (N−k)H.

In all cases send the polygon to (x,y,a−1,b). The section of (N−1)J(P) at its two nonnegative integer coordinates u,v is precisely (N−1−u−v)P; substituting u=a−1,v=b yields (N−k)P. The construction is invertible. This identifies actual lattice points and orientations, not merely equal generating functions. The triangular base gives a 4-simplex, the square base a doubly pyramided square, and the hexagonal base a doubly pyramided hexagon. For example, with N steps the hexagon count is (N(N+1)/2)²; shifting whether n denotes points per side or radius shifts the index in the displayed source sum.

## The centered triangular-number grid

**Additional exact answer.** With N layers, including the origin and the lattice points on the concentric triangles of radii 1,…,N, the number of equilateral triangles is

```math
\binom{N+3}{4} + 7 \binom{N+2}{4} + \binom{N+1}{4}.
```

The first positive values are 1,12,51,145,330. Binomial coefficients of nonnegative top smaller than the bottom are zero.

Indeed, the three sectors of a centered 3-gon, with integer coordinates in successive 120° ray bases, consist of all points of the triangular lattice in the ambient equilateral triangle with vertices (N,N\zeta^2,N\zeta^4), where ζ=exp(iπ/3). Each successive pair of rays is a unimodular basis for Λ=Z[ζ], so all lattice points in the ambient triangle are included. Translating by -N and dividing by ζ²−1 sends that ambient triangle to the usual triangular simplex of size N. The plane lattice becomes (ζ²−1)^(-1)Λ. It has index three over Λ and is generated modulo Λ by (−1−ζ)/3, since (ζ²−1)^(-1)=(-1−ζ)/3. Therefore, after multiplying the barycentric coordinates by 3, its allowed points are exactly

```math
(i,j,k)\in \mathbb{Z}_{\ge 0}^3,\qquad i+j+k=3N,\qquad i\equiv j\equiv k \pmod 3.
```

Use the triangular normal form above, now with scaled coordinates. Let d=(a,b,0), let σ be cyclic permutation, and let t be the nonnegative translation triple. The vertices are t+d,t+σd,t+σ²d. Differences between successive triples have all coordinates congruent mod 3 exactly when b≡−a mod 3 (take d−σd=(a,b−a,−b)). Thus a+b=3r for some 1≤r≤N. Of the 3r possible orientations a=1,…,3r, each residue of a mod 3 occurs r times. For each orientation, the translations are precisely

```math
t_i \equiv v-d_i \pmod 3,\qquad v\in\{0,1,2\},\qquad \sum_i t_i = 3(N-r).
```

When a≡0, the least nonnegative residues for t have sum 0,3,6 respectively, giving binom(N−r+2,2)+binom(N−r+1,2)+binom(N−r,2) translations. Otherwise the three least residues are a permutation of 0,1,2 and sum to three in every case, giving 3 binom(N−r+1,2) translations. Thus on summing over orientations the r term is

```math
r [\binom{N-r+2}{2} + 7 \binom{N-r+1}{2} + \binom{N-r}{2}].
```

The stated formula follows from ordinary binomial convolution (or the generating series x(1+7x+x²)/(1−x)^5 for N≥0).

## Prior work and what is new

- **Triangle case.** The bijection between 4-element subsets of $`\{1,\dots,n+2\}`$ and equilateral triangles in the $`n`$-points-per-side triangular grid is Kagey's: applet and blog post of 5 April 2021, and P. Kagey, *A proof without words: triangles in the triangular grid*, [arXiv:2211.00186](https://arxiv.org/abs/2211.00186) (2022). The count itself is classical (OEIS [A000332](https://oeis.org/A000332), comment of I. Larrosa Cañestro, 2002, with L. Reid's proof linked there).
- **Square and hexagon counts.** The counts $`\sum_k k(n-k)^2`$ (OEIS [A002415](https://oeis.org/A002415); proof in the comments of [A051602](https://oeis.org/A051602)) and $`(n(n+1)/2)^2`$ for hexagons (OEIS [A000537](https://oeis.org/A000537), comment of 2006) are classical, by the same "k inscribed shapes per bounding box" argument the source displays as a sum.
- **Centered triangular grid.** The values $`1,12,51,145,330,\dots`$ and the generating function $`x(1+7x+x^2)/(1-x)^5`$ are OEIS [A236770](https://oeis.org/A236770) (B. Berselli, 2014), defined there by the formula $`n(n+1)(3n^2+3n-2)/8`$ with no geometric interpretation; the identification with equilateral triangles in the centered triangular grid was not found elsewhere.
- **What this entry adds.** The identification of the three four-dimensional polytopes as the join $`J(P)`$ (two successive lattice pyramids) over the base polygon, with one bijection of the same form in all three cases, and the centered-triangular-grid count with proof.

## Reproducibility

`python3 checks/check_double_pyramids.py` (standard library only; about 0.5 s) brute-forces, for $`N=1,\dots,10`$, the equilateral triangles, squares and regular hexagons in the triangular, square and centered hexagonal grids and the equilateral triangles in the centered triangular grid, asserts the four closed forms above and prints one line per $`N`$, ending `10 715 1210 3025 4510`. The computation is SANITY-ONLY: the proofs above do not use it.

## Checks and prior scope

The source already knows the three ordinary counts, and the author has a bijection for the triangular case. We give a common geometric bijection for all three, and the separate centered count as a companion within the same entry. Searches of the source wording, exact centered count and initial values, public proof repositories and our prior ledger did not locate the common double-pyramid bijection or centered formula in the stated conventions. Check scripts compare the formulas with direct small-grid counts. The optional hyperbolic direction is a separate open question, not claimed.
