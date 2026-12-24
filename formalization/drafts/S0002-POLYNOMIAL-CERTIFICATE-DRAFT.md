# Schäffer S0002: alternative exact polynomial positivity certificate

**Status:** exact integer/rational arithmetic replay passed; intrinsic polynomial-degree argument below is a mathematical proof route, not yet checked in Lean. This is a replacement route for the numerical/interpolation step of the existing manuscript, not a new ranked result or full girth formalization. Independent actual AC/energy lower-bound proof work is separate.

## 1. Why the directional function is a polynomial

Use the polynomial f of degree at most 24 from the manuscript. For a unit normal n choose a positively oriented orthonormal frame (e₁,e₂,n), and put z=e₁−i e₂ and its complex conjugate z̄. Thus e(θ)=(z exp(iθ)+z̄ exp(−iθ))/2. In the m-th Fourier coefficient of any monomial of total degree d≤24 in F=f(e(θ)), every term consists of a factors of z and b factors of z̄ with a+b=d and a−b=m. The constant factors are rational numbers from f. Each term in the Fourier coefficient of A=Df(e(θ))[n] of frequency m similarly has a+b=d−1, a−b=m, and one additional factor which is a coordinate of n.

The square of the amplitude is four times the complex Fourier coefficient times its conjugate. For a cross term between two Fourier monomials of the same frequency, the total numbers of z and z̄ agree: a+b'=b+a'. Pair the factors arbitrarily. Each paired product is
```
z_i z̄_j = δ_ij − n_i n_j + i(e₁_i e₂_j − e₂_i e₁_j)
         = δ_ij − n_i n_j + i∑_k ε_ijk n_k.
```
(The sign is fixed by the chosen definition z=e₁−i e₂ and positive frame orientation.) Thus each product is a polynomial of degree ≤2 in n. For F there are (d+d')/2 pairs, yielding degree ≤d+d'≤48; for A there are (d+d'−2)/2 pairs and two extra normal factors, again degree ≤48. The finitely weighted amplitude-square expression in the manuscript is therefore a real polynomial in n, of degree ≤48 on the unit sphere.

The directional second variation is invariant under all signed coordinate permutations: the polynomial f is invariant, an orthogonal coordinate change takes its great circle and derivative to the transformed circle and derivative, and reversal of frame orientation or of normal changes phase or conjugation, not squared Fourier amplitude. Average the ambient polynomial over the finite signed-coordinate-permutation group to make it invariant on all of R³ without changing the function on the sphere or increasing degree. Invariance under the three sign changes makes it a symmetric polynomial in X=n₁², Y=n₂², Z=n₃², of degree ≤24. The fundamental theorem of symmetric polynomials, with the weighted degrees of e₁=X+Y+Z, e₂=XY+YZ+ZX, e₃=XYZ, expresses it in elementary symmetric polynomials with weighted degree ≤24. One may see the degree statement by performing the usual leading-monomial elimination on each homogeneous component.

On the unit sphere e₁=1. Setting r=(3(X²+Y²+Z²)−1)/2=1−3e₂ and t=27e₃, the exact directional function is a polynomial
```
q*(n) = Σ_{2a+3b≤24} c_ab r^a t^b,
```
with exactly 61 possible monomials. This argument uses the actual Fourier expression and does not infer a polynomial degree from a fit.

## 2. Exact identification, not numerical fit

The executable certificate in the companion Python source computes the original integer Laurent evaluator at 100 distinct rational-direction grid points. The first 61 points define the evaluation matrix for the 61 monomials above. On mapping its rational entries to the prime field mod 1,000,000,007 the determinant is the nonzero residue 378,478,294; all denominators are invertible. Therefore the rational matrix is nonsingular, so the exact rational coefficient table embedded in the script is uniquely determined by the actual values. The remaining 39 points are independently held-out checks, not used to fit or identify the polynomial.

The Python code ports the literal Laurent arithmetic from the manuscript's exact verifier to integer coefficient pairs, and uses fractions throughout. It independently verifies all 100 exact equalities, rather than evaluating approximate amplitudes or relying on floating-point fitting.

## 3. Three exact cells certify positivity everywhere

By signed-coordinate symmetry it is enough to take ordered squares X≥Y≥Z≥0, X+Y+Z=1. This wedge is the convex hull of (1,0,0), (1/2,1/2,0), (1/3,1/3,1/3). Parametrize it surjectively by u,v∈[0,1] with
```
X = 1-u/2-(2/3)(1-u)v
Y = u/2+(1/3)(1-u)v
Z = (1/3)(1-u)v .
```
Indeed u=2(Y−Z), and v=3Z/(1−u) if u<1; at u=1 necessarily Z=0. The composed polynomial q−1/16 has tensor degree (24,24). Transform its rational power coefficients to tensor Bernstein coefficients using
```
b_ij = Σ_{a≤i,b≤j} c_ab (choose(i,a)/choose(24,a)) (choose(j,b)/choose(24,b)).
```
Here c_ab denotes the power coefficient after composition and subtraction, not the table in Section 2. This is the binomial identity expressing each monomial in degree 24 Bernstein basis. Since each Bernstein basis is nonnegative and sums to 1, the minimum coefficient is a rigorous lower bound on the polynomial. Subdivision at the midpoint uses exact de Casteljau averaging of adjacent coefficients; split first in u, then split only the left-hand rectangle in v. These three rectangles cover the entire unit square.

The exact minimum coefficients of q−1/16 on the three Bernstein control arrays are:
- u∈[0,1/2], v∈[0,1/2]: 3812596152723005838179197 / 35984904514783150080000000.
- u∈[0,1/2], v∈[1/2,1]: 6928373060414301055797014725256583181823 / 36741810468933914019009303454679040000000.
- u∈[1/2,1], v∈[0,1]: 215375891226138942957601841815087295123 / 1327767289673501127733820113551360000000.

All three exceed 5/48, so the same certificate actually gives q*>1/6 on the whole sphere. In particular it implies the original 1/16 bound needed for the perturbative girth theorem without the manuscript's 2,701-point grid, finite trigonometric Bernstein derivative and spherical covering argument. Its exact source and results are saved together. No new girth claim is being added until the identity and finite arithmetic have a kernel-checked bridge to the actual Fourier expression.

## Reproducibility

Run the accompanying self-contained Python script with SymPy installed. It independently computes the actual Laurent values, determinant mod the prime, exact tensor coefficient conversion and dyadic subdivisions. Its output on 23 December UTC matched all 100 rational sample values and the exact minima listed above. The polynomial and determinant/cell arithmetic are still not converted to a Lean certificate; neither numerical sample agreement nor a Python run constitutes a new green badge.
