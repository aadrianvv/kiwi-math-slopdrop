> **ID:** `Wave 46.4` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2026
> **Target / Source:** [MathOverflow 508744](https://mathoverflow.net/q/508744)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/exact-rotated-square-spectrum.py`](checks/exact-rotated-square-spectrum.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Scope & Prior-Work Credit:** Algorithmic answer to MO 508744 (no closed form). The endpoints of the generic interval are the minimum and maximum generic counts already computed exactly by critical-direction enumeration in the OEIS A354702 program (Pfoertner, Nov 2026; A354702, A354704, A293330); new here are the full closed spectrum including boundary-only values, the interval theorem and the rational-rotation restriction.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-46-4.md)

---

# The exact lattice-point spectrum of a rotated integer-side square

**Algorithmic answer to [Haoran Chen, MathOverflow 508744](https://mathoverflow.net/questions/508744/possible-numbers-of-integer-points-that-an-n-by-n-square-can-cover?r=31) (2026).** There is an explicit finite spectrum rule for every side length $`n`$, using $`O(n^4\log n)`$ elementary arithmetic and bounded-degree algebraic comparisons, including every simultaneous boundary contact. The generic counts form a consecutive interval. Any count outside it must be realized at a rational rotation. The rule below returns the entire set, not just extrema or sampled values. No simpler closed form for its endpoints is asserted.

**Statement.** For an integer $`n\ge1`$ let $`E(n)`$ be the set of numbers $`\#(Q\cap\mathbb Z^2)`$ over all closed $`n\times n`$ squares $`Q`$ in the plane (any position and rotation), as asked in the source. Call $`Q`$ generic if no lattice point lies on its boundary. (i) The rule below computes $`E(n)`$ exactly with $`O(n^4\log n)`$ exact operations. (ii) The counts of generic squares form an interval $`[m(n),M(n)]`$, and $`\min E(n)=m(n)`$. (iii) Every element of $`E(n)`$ outside $`[m(n),M(n)]`$ is attained only by squares whose rotation has rational sine and cosine. (iv) $`E(4)=[12,18]\cup\{20,25\}`$ (by the bundled exact computation).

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

The thread already gives under- and over-count examples (Orlov: fewer than $`n^2`$; Baily: the $`45^\circ`$ square with $`2z^2-2z+1`$ points, $`z=\lceil n/\sqrt2\rceil`$, [OEIS A235337](https://oeis.org/A235337)), so the guess in the question was already refuted there. [OEIS A293330](https://oeis.org/A293330) (minimum strictly inside a non-aligned square; terms originally numerical estimates) and [A354702](https://oeis.org/A354702) (minimum for $`w\times h`$ rectangles without perimeter points) give the lower end $`m(n)`$; since 13 Nov 2026 A354702 links a Python program contributed by H. Pfoertner that computes the generic minimum and maximum exactly (A354702, A354704) by the same reduction to critical directions $`d\cdot e=k`$ with one rational direction per open interval, confirming A354702 up to $`20\times20`$. The values $`m(n)`$, $`M(n)`$ computed here for $`n\le8`$ agree with the diagonals of A354702 and A354704. None of these gives the full closed-square spectrum, the interval property or the rational-rotation restriction. [Casework on circles](https://mathoverflow.net/questions/453500/advice-on-results-for-balls-on-regular-n-dimensional-grids) is a neighboring geometric problem, not an earlier solution. Endpoint arrangements and difference arrays are standard; the finite exact orientation reduction, complete spectrum and rational boundary restriction are the contribution as scoped. Earlier-wave title/ID and public prior-art checks found no matching full rule.

## Reproducibility

**Role of the computation: MIXED.** Parts (i)–(iii) are proved in the text and do not use the script. The value of $`E(4)`$ in (iv), and hence the missing count 19, rests on the bundled exact computation (THEOREM-CRITICAL for that example).

`checks/exact-rotated-square-spectrum.py [N]` (Python 3 standard library only; default N = 8) implements the rule above in exact integer arithmetic over real quadratic fields: all critical angles, one rational angle per open interval, endpoint strata in doubled center coordinates on $`[-4,4]^2`$ and a two-dimensional difference array. For each $`n\le N`$ it prints the generic interval ("open strata"), the remaining closed counts ("boundary-only") and the number of angles examined, and asserts that the generic counts form an interval. Expected output (about 7 s):

```
1: open strata 0..2; boundary-only [4]; 119 orientation samples
2: open strata 2..5; boundary-only [6, 9]; 171 orientation samples
3: open strata 7..13; boundary-only [16]; 211 orientation samples
4: open strata 12..18; boundary-only [20, 25]; 231 orientation samples
5: open strata 21..32; boundary-only [36]; 457 orientation samples
6: open strata 32..41; boundary-only [42, 49]; 563 orientation samples
7: open strata 40..53; boundary-only [56, 64]; 595 orientation samples
8: open strata 57..72; boundary-only [81]; 697 orientation samples
```

So $`E(n)`$ is the union of the interval and the boundary-only list on each line.
