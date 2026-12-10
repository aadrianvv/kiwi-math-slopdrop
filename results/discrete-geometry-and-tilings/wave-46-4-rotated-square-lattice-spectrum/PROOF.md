> **ID:** `Wave 46.4` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2026
> **Target / Source:** [MathOverflow 508744](https://mathoverflow.net/q/508744)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/exact-rotated-square-spectrum.py`](checks/exact-rotated-square-spectrum.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The exact lattice-point spectrum of a rotated integer-side square

**Algorithmic answer to [Haoran Chen, MathOverflow 508744](https://mathoverflow.net/questions/508744/possible-numbers-of-integer-points-that-an-n-by-n-square-can-cover?r=31) (2026).** There is an explicit finite spectrum rule for every side length $`n`$, using $`O(n^4\log n)`$ elementary arithmetic and bounded-degree algebraic comparisons, including every simultaneous boundary contact. The generic counts form a consecutive interval. Any count outside it must be realized at a rational rotation. The rule below returns the entire set, not just extrema or sampled values. No simpler closed form for its endpoints is asserted.

## Explicit exact rule

Write $`e=(\cos\theta,\sin\theta)`$ and $`f=(-\sin\theta,\cos\theta)`$, with $`0\le\theta\le\pi/4`$ by square-lattice symmetry. Use doubled center coordinates $`(U,V)=(2e\cdot c,2f\cdot c)`$. The domain $`[-4,4]^2`$ suffices for $`(U,V)`$: translate the center to $`[0,1]^2`$ in fixed Cartesian coordinates, which in the rotated axes has coordinate moduli at most $`\sqrt2`$. Conversely every center in the rotated domain is legal, and a square with such a center is contained in the Euclidean disk of radius $`(n+4)/\sqrt2`$ about the origin. Put $`B=\lfloor(n+4)/\sqrt2\rfloor`$ and let $`P`$ consist of the integer points of $`[-B,B]^2`$.

For each $`p\in P`$ form the closed coordinate rectangle

```math
R_p(\theta)= [2e\cdot p-n,2e\cdot p+n]\times[2f\cdot p-n,2f\cdot p+n].
```

The lattice-point count of the square centered at $`(U,V)`$ is the number of these rectangles containing $`(U,V)`$. Include the four edges of the domain in the lists of coordinate endpoints.

Take the angle list consisting of $`0,\pi/4`$, all angles in that interval solving either

```math
a\cos\theta+b\sin\theta=d,\qquad
|a|,|b|\le 2B,\quad d\in\{0,n,-n\},
```

or

```math
2a\cos\theta+2b\sin\theta=d,\qquad
|a|,|b|\le B,\quad d\in\{\pm4\pm n\},
```

dropping identities, and one angle from each intervening open interval. The first equation records coincidences between two endpoints of the same coordinate, using differences of lattice points; the second records crossings of a domain boundary. The perpendicular projection adds no new coefficient pairs, because it rotates the coefficient box by 90 degrees. One test per angular interval suffices: ordering of the endpoint lists cannot change in that interval, so all membership patterns of the center strata are the same. The critical angles themselves must also be included, as coinciding endpoints permit extra boundary values.

At each retained angle, partition each of $`[-4,4]`$'s two copies into singleton endpoints and open gaps, in order. Intersect the rectangles with the domain and discard empty intersections. For each of the pairs of one-dimensional strata, add up the rectangles that cover it, and include that sum in the spectrum. Membership in each product stratum is constant, all strata are nonempty, and all center configurations occur in a stratum. This is the claimed exact finite rule.

## Exact implementation and complexity

There are $`O(n^2)`$ angle equations and at most two solutions each. Solve $`a\cos\theta+b\sin\theta=d`$ by intersecting the line with the unit circle, using coordinates

```math
(\cos\theta,\sin\theta)=
\frac{(ad,bd)\pm\sqrt{a^2+b^2-d^2}\,(-b,a)}{a^2+b^2}.
```

Order the solutions by sine, which is injective in the angular domain. One may sample a gap using rational $`\tan(\theta/2)`$ strictly between its endpoints; bisection and exact comparisons suffice. Throughout a chosen rotation the coordinates lie in one real quadratic field (or the rationals). Squaring after checking signs compares expressions in distinct quadratic fields as well; the replay implements these comparisons without floating point.

For any given angle only $`O(n)`$ endpoints of either coordinate can occur in $`[-4,4]`$: for fixed $`p_y`$, each first-coordinate boundary strip has bounded width in $`p_x`$, using $`\cos\theta\ge1/\sqrt2`$; use the other slicing direction for the second coordinate. Sorting these endpoints and finding the range of consecutive stratum indices covered by each rectangle costs $`O(n^2\log n)`$ or less. A two-dimensional difference array computes all coverage numbers in another $`O(n^2)`$ operations at that angle. Thus the full spectrum uses $`O(n^4\log n)`$ arithmetic comparisons and operations (up to polylogarithmic factors for integer bit complexity), polynomial in side length rather than its bit length.

## Generic interval and rational boundary exceptions

A generic square here has no lattice point on its boundary. Its count does not change under sufficiently small perturbations. Between any two generic configurations in the connected rotation/translation space, take a path perturbed to avoid simultaneous boundary contacts and to cross individual boundary surfaces transversely. This is possible because two distinct contacts impose two independent equations on center/angle locally, except possibly at discrete coincidences of parallel projection endpoints; at such angles, equality with their common endpoint still imposes one further condition on the center. Contacts at a corner also impose two constraints. More explicitly one may work over a bounded center box containing the path; only finitely many lattice points matter, and each set of simultaneous contacts is a finite union of arcs and points in the three-dimensional parameter domain, which a piecewise smooth path can avoid. Each single crossing changes the count by one. So all integers from the smallest to the largest generic count occur generically. The smallest closed count equals the smallest generic count: near any configuration a generic perturbation can lose boundary points but cannot gain any point from outside the closed square.

In fact for a square at angle with irrational sine or cosine, its closed count is always generic for some nearby placement:
- If the slope is rational but the sine or cosine is irrational, a primitive integer direction along a square axis has irrational length $`h`$. Differences of lattice projections on that axis lie in $`(1/h)\mathbb Z`$, so opposite sides separated by the integer $`n`$ cannot both contain a lattice point. Translate the center slightly towards each occupied side, independently in the two axes.
- If the slope is irrational, each side contains at most one lattice point. Let $`X`$ be the finite set inside or on the square. In a projected direction with width exactly $`n`$, the maximizing and minimizing lattice points are unique, so the width is differentiable nearby. If both projected widths equal $`n`$, their equations have integer coefficient rows in $`(\cos\theta,\sin\theta)`$ and the same nonzero right side $`n`$. The rows cannot be independent (that would give rational coordinates), so they coincide. The two widths then have equal derivatives as functions of angle. If only one width equals $`n`$, just use that derivative. In either case the active width derivatives are nonzero: a zero derivative at width $`n`$ would say the corresponding lattice difference is exactly $`n`$ times the projected axis, forcing rational coordinates. Rotate slightly in the direction making the active widths less than $`n`$. In the rotated axes, the allowable center interval for precisely containing $`X`$ then has positive length in both coordinates, and a center arbitrarily close to the original can place all of $`X`$ in the interior. All outside points stay outside by sufficiently small perturbation.

Therefore only rotations with rational sine and cosine can produce values beyond the generic interval. In the exact rule this is an optional shortcut for the boundary-only component. The arm from the original question predicting a contiguous band is false even aside from the suspected endpoints: for $`n=4`$ the full spectrum is $`[12,18]\cup\{20,25\}`$, so 19 does not occur.

## Prior and scope

The thread already gives under- and over-count examples and notes the role of the $`45^\circ`$ orientation. [OEIS A293330](https://oeis.org/A293330) gives numerical estimates for an open, non-axis-aligned minimum, and [A354702](https://oeis.org/A354702) gives empirical upper bounds on open-rectangle minima using selected critical-looking angles and positions. Neither is the exact full closed-square spectrum rule. [Casework on circles](https://mathoverflow.net/questions/453500/advice-on-results-for-balls-on-regular-n-dimensional-grids) is a neighboring geometric problem, not an earlier solution. Endpoint arrangements and difference arrays are standard; the finite exact orientation reduction, complete spectrum and rational boundary restriction are the contribution as scoped. Earlier-wave title/ID and public prior-art checks found no matching full rule.
