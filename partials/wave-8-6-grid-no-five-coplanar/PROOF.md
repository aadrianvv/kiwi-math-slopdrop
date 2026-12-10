> **ID:** `Wave 8.6` · **Category:** Partial Theorem
> **Field:** Discrete geometry and tilings · **Source Year:** 2018
> **Target / Source:** [Discrete geometry: Green Problem 74, current list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=36)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/GRID-PRIOR-BASELINE-AND-LIFT-REDUCTION.md`](supporting/GRID-PRIOR-BASELINE-AND-LIFT-REDUCTION.md), [`supporting/GRID-TWO-QUADRIC-BARRIER.md`](supporting/GRID-TWO-QUADRIC-BARRIER.md)
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A finite-field product construction for no five coplanar grid points

Wave 8 #6, launch partial. Let B_d(N) be the largest size of a subset of [N]^d meeting every real affine two-plane in at most four points. For d≥3, write d=9k+r, 0≤r≤8. Then

```math
B_d(N) \ge c_d N^{4k + \max(0,\lfloor (r-1)/2 \rfloor)}.
```

The convention for r=0,1,2 is that the residual factor is omitted. This is a construction, not a sharp exponent claim. Axis-parallel fibers give the elementary upper bound 4N^(d−2).

## Blocks

For m=1,2,3,4 take K=F_(p^m). Embed the graph

```math
X_m = \{(x,x^2,f(x)) : x\in K\} \subset \mathbb{F}_p^{2m+1},
```

where f is a scalar homogeneous form over F_p of degree 3 or 4 that is nonzero at every nonzero vector. Take x³ for m=1, a homogeneous cubic from an irreducible cubic dehomogenized over F_p for m=2, and the extension norm for m=3,4. The binary form is also nonzero at the point at infinity by monicity. The square and norm are interpreted in a fixed F_p basis.

A line has at most two graph points: if its projection on x has rank zero the graph gives at most one, otherwise the nonzero quadratic term u² prevents the x² coordinate from being affine-linear identically along the line. For a two-plane there are three cases.

- Projection to x has rank zero: at most one point.
- Rank one: parametrize its projected line by x₀+tu. The allowed output points for each t lie in an affine line whose direction is independent of t. Modulo that direction the output curve must be affine-linear. The top-degree coefficient of the scalar f coordinate is f(u)≠0, while the degree-two coefficient has nonzero square part u². These two coefficient vectors are independent, so at least one quotient equation is a nonzero polynomial in t of degree at most four. Each valid t gives one graph point.
- Rank two: the output coordinates of the plane are affine functions of the two input parameters s,t, with x=x₀+su+tv and u,v independent over F_p. Extend scalars to an algebraic closure. Apply two distinct field embeddings of K to the square-coordinate equations with distinct values of v/u; they exist because v/u∉F_p. The leading forms of these two equations are squares of nonproportional linear forms. Their gcd is one, so the two affine quadratics have no common component (a common factor would have a leading factor in both). Bézout gives at most four intersection points, in particular over F_p.

## Products and lifting

Cartesian products preserve both properties (no three on a line and no five on a plane). A line has an injective projection to some nonconstant factor. A plane either projects injectively to a factor, or all factor projections have rank at most one. In the latter case there are two rank-one projections with different kernels, since all the kernel intersections together are zero. The product of these two projections is injective on the plane, and each projection allows at most two points, giving at most four pairs.

Use k nine-dimensional blocks and one best residual block. Take a prime N/2<p≤N and represent the finite coordinates by numbers in [p]. Five coplanar real points would have all 3×3 difference minors zero over the integers and hence rank at most two after reduction modulo p. Distinct representatives remain distinct. Thus the finite-field property gives the asserted real-grid lower bound.

Related existing subspace-evasive constructions are cited in [Green's preceding Problem 73](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=35), including Dvir–Lovett; proving an upper bound of a constant on intersections is not the same as achieving exactly four. The algebraic ingredients above are standard. No best-known or priority claim is made for this assembled lower bound.
