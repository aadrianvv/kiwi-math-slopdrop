# Kuperberg's maximum of the filled join, n >= 3: status

AI-generated research draft, not peer reviewed. **Verdict: PARTIAL. The conjecture is open here for general bodies in every dimension n >= 3; no counterexample was found.** Proved results are in PROOF.md.

Source: G. Kuperberg, *From the Mahler conjecture to Gauss linking integrals*, [arXiv:math/0610904](https://arxiv.org/abs/math/0610904), §1 (definition), §5.1 p. 9 (conjecture).

## Definition (from the paper)
K^± = {(x,y) in K x K° : x.y = ±1}. K^♦ is the filled join of K^+ and K^-: all λu+μv with u in K^+, v in K^-, λ,μ >= 0, λ+μ <= 1. Conjecture: |K^♦| is largest for the cube C_n, where C_n^♦ = C_n x C_n°, volume 4^n/n!.

## Proved (PROOF.md)
- |K^♦| <= 4^n/n! for every K built from planar bodies, intervals and ellipsoids of any dimension by linear maps, polarity, products and l_1-sums. In R^3 this covers cylinders and double cones over planar bodies.
- Planar: P <= det M <= 16 and 2P + det M <= 32. This contains |K^♦| <= 8 for n = 2.
- If the conjecture holds in all dimensions then Σ k!(n-k)! T_k(K) <= 8^n for every K; for n=3: 3P + tr(A(K)A(K°)) <= 128.

## The planar draft
Read in full. The identity 3|K^♦| = P + det M and the slide formula (its (3)) were re-derived and are correct. The bound |K^♦| <= 8 is re-proved in PROOF.md by a different choice of slide that does not use its Cauchy–Schwarz estimate (4). Its equality statement, its convexity section and HANNER.md were read but not re-proved.

## Formulas
With H = D^2(||.||_K^2/2): |K^♦| = C(2n,n)^{-1} ∫_K∫_K det(H(x)+H(z)) dx dz.
n=3: |K^♦| = (P + tr(A(K)A(K°)))/10, P = |K||K°|, A(K) = ∫_{∂K} ν ν^T/h_K dS (the matrix of the Lutwak–Yang–Zhang ellipsoid).
l_p balls: T_k = 4^n C(n,k) M_k M_{n-k}, M_k = Γ(1+1/p)^{n-k} Γ(1+1/q)^k / Γ(1+(n-k)/p+k/q) (derivation: separable parametrisation of the neck; used for numerics only).

## Values (`table.py`, `n2.py`, `n3.py`)
| n | ball | cube 4^n/n! | ratio |
|---|---|---|---|
| 2 | 6.5797 | 8 | 0.8225 |
| 3 | 7.0184 | 10.6667 | 0.6580 |
| 4 | 5.5662 | 10.6667 | 0.5218 |
| 5 | 3.5184 | 8.5333 | 0.4123 |
| 10 | 0.03604 | 0.28896 | 0.1247 |
| 20 | 5.066e-9 | 4.519e-7 | 0.0112 |

The ratio decreases for n = 1..20. It behaves like (π/4)^n up to a power of n.

l_p balls, ratio to the cube (p and its dual exponent agree):

| n | p=1.01 | 1.1 | 1.35 | 1.5 | 2 | 3 | 10 |
|---|---|---|---|---|---|---|---|
| 2 | 0.9903 | 0.9264 | 0.8527 | 0.8363 | 0.8225 | 0.8363 | 0.9207 |
| 3 | 0.9807 | 0.8549 | 0.7142 | 0.6835 | 0.6580 | 0.6835 | 0.8438 |
| 4 | 0.9712 | 0.7883 | 0.5952 | 0.5549 | 0.5218 | 0.5549 | 0.7726 |
| 5 | 0.9617 | 0.7267 | 0.4951 | 0.4492 | 0.4123 | 0.4492 | 0.7072 |

n = 3: cube and octahedron 10.667; hexagonal prism and bipyramid 9.6; octagonal prism 9.391; cuboctahedron (and its polar, the rhombic dodecahedron) 8.533; icosahedron (and dodecahedron) 8.095; ball 7.018. Random polytopes and hill climbing (up to 22 vertices) never exceeded 10.667 beyond rounding, and every climb ended at that value. n = 4: hexagon x hexagon 8.871 against 10.667. The 24-cell was not computed.

## What is missing, and routes tried
1. **n = 3, general body.** Needed: P + tr(A A°) <= 320/3. Numerically tr(A A°) + βP is maximal at Hanner polytopes for β <= 7 but not for β >= 8, so there is room. The obstacle: the known reverse inequality det A(K) <= 64|K| uses a position adapted to K, and the bound needs K and K° in good position at the same time.
2. **A stronger statement seen numerically:** S = ∫_{∂K} 2|K°|ν^⊥| dS <= 96 (Holmes–Thompson area of the unit sphere is largest for the cube). As tr(A A°) <= S this would give tr(A A°) <= 96, but not the full inequality. No proof or reference found.
3. **Vertex slides.** In the plane the functional is convex along slides that keep the area. In R^3 the cube is a strict local maximum when one vertex pair moves, so convexity along slides cannot hold; the plane proof does not carry over.
4. **Unconditional bodies in R^3.** Numerically (`sect2.py`, `defi.py`) |K^♦| <= (1/3) Σ_i |((K∩e_i^⊥) x I)^♦|, with equality also for non-Hanner bodies such as the unconditional hull of (1,1,0) and (h,0,1). With PROOF.md this inequality would settle unconditional bodies in R^3. **Unproved.** For one fixed coordinate i it is false (ratio up to about 1.074, `sect.py`). The natural split |K^♦| = B_i - Q_i with Q_i >= 0 (the monotonicity argument that works for n = 2) also fails: Q_i can be negative (`unc3b.py`).
5. **l_p balls.** "Goodness" in the sense of PROOF.md reduces to Σ_k binom(n, n/2+d(k-n/2)) <= (2/(Γ((3+d)/2)Γ((3-d)/2)))^n for 0 <= d <= 1. It holds on a grid for n <= 40 (`lpgood.py`); not proved. Equality for n = 1.
6. **Symplectic heuristic.** 4^n/n! is the volume of the ball of capacity 4, and K x K° has capacity 4. A symplectic embedding of the interior of K^♦ in that ball would prove the conjecture. Not pursued.

## Literature
Searched: arXiv (API and web), OpenAlex (188 works citing Kuperberg's paper; the titles of the 95 dated 2018 or later were read), Crossref, Zenodo ("filled join": no hits), a web search restricted to hexagonmath.org and zenodo.org, and the Fradelizi–Meyer–Zvavitch survey [arXiv:2301.06131](https://arxiv.org/abs/2301.06131), whose passages on Kuperberg's paper mention only his other conjecture (on ∫∫ (x.y)^2). No result on the maximum of |K^♦| was found. zbMATH Open returned no result for one query, which is weak evidence. The full texts of most citing papers were not read.
