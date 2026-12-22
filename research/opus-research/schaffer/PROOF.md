# Sausages have the connected intersection property

AI-generated research draft, not peer reviewed. 22 December 2026.

**What this file is.** A complete proof of the *easy* direction (converse) of the characterisation behind Schäffer's Problem 11.
The hard direction, which is what Schäffer asked, is a published theorem of P. Mani-Levitska (Israel J. Math. 54 (1986), 71–80);
see [STATUS.md](STATUS.md). It is **not** proved here. No novelty is claimed: the converse is probably known to the authors
concerned, but the abstract and the zbMATH review do not state it, so it is written out.

**Notation.** For a segment I ⊂ R³ (possibly a point) and r > 0, the sausage is K = {x : d_I(x) ≤ r}, where d_I is the distance to I;
its boundary is {d_I = r}. The image of a sausage under any isometry, proper or not, is a sausage with the same r and the same
segment length.

**Theorem.** Let I, J be segments of equal length (possibly 0) and r > 0. Then S = {x : d_I(x) = d_J(x) = r} is empty or connected.
So a sausage, and in particular a sphere, meets every congruent copy of itself in an empty or connected set.

## 0. Preliminaries

Outside I, d_I is C¹ and its gradient u(x) = (x − a)/d_I(x), with a the nearest point of I, is locally Lipschitz (the nearest-point
map is 1-Lipschitz). Write v, b for the same objects for J. Two facts at a point x with d_I(x) = d_J(x) = d > 0:

- (F1) If u = v, then a = x − du = b, so a ∈ I ∩ J.
- (F2) If u = −v, then I lies in {y : (y − a)·u ≤ 0} and J in {y : (y − b)·u ≥ 0}, and b − a = 2du. Hence dist(I, J) = 2d, and x is the
  midpoint of a pair (a, b) realising this distance.

## 1. I ∩ J = ∅ (lengths arbitrary)

Put 2r₀ = dist(I, J) > 0, E = {d_I = d_J} and m = d_I restricted to E. On E we have |a − b| ≤ 2m, so m ≥ r₀; in particular m > 0. By
(F1) the gradient u − v of d_I − d_J never vanishes on E, so E is a closed C¹ surface in R³.

**The minimum set.** Let M = {m = r₀}. If m(x) = r₀, then |a − b| = 2r₀, so x is the midpoint of a closest pair; conversely such midpoints
lie in M. For a closest pair, w = b − a is the point of the compact convex set J − I nearest to 0, so w does not depend on the pair. Thus
M = (I ∩ (J − w)) + w/2 is a point or a segment. At points of M, u = w/|w| = −v.

**E is connected.** The function m is proper on E. Each component of E is closed in R³, so m has a minimum on it. There u is
parallel to u − v (Lagrange), hence u = ±v, hence u = −v, and by (F2) the point is in M. As M is connected, there is only one component.

**E \ M is connected.** Near M the derivative of d_I − d_J in the direction w is nonzero. M is a compact subset of a plane w^⊥ + const. So for a
small convex neighbourhood U of M in that plane, the part of E in a thin slab over U is the graph of a function on U. The set U \ M is connected,
because M is a point or a segment in the plane. A path in E between two points of E \ M that meets M can be rerouted inside the graph over U \ M,
from a point just before its first visit to M to a point just after its last visit.

**No other critical values.** On a neighbourhood of E \ M in R³ let N = (u − v)/|u − v| and X = u − (u·N)N. X is locally Lipschitz. On E \ M it is
nonzero, since X = 0 would give u = ±v, which (F1) and (F2) exclude. The flow of Y = X/|X|² keeps d_I − d_J constant, so it preserves E, and along it
m grows at unit speed, since u·X = |X|². For r₀ < t₁ < t₂ the set {t₁ ≤ m ≤ t₂} is a compact part of E \ M on which |X| is bounded below. So a
trajectory starting on E \ M exists for all values of m in (r₀, ∞). Following it to the level r defines a continuous map of E \ M onto {m = r} (it
fixes that level), for every r > r₀.

**Conclusion.** S = {m = r}. It is empty for r < r₀, equal to M for r = r₀, and a continuous image of the connected set E \ M for r > r₀. ∎

## 2. I and J meet and are not collinear

Then I ∩ J is one point; take it to be 0. Let n be a unit normal of the plane spanned by I and J. Choose unit vectors e₁, e₂ and δ > 0 with
[0, δ]e₁ ⊂ I and [0, δ]e₂ ⊂ J. Let T be the set of points ru, where |u| = 1 and u lies in the normal cones of both I and J at 0. Then T ⊂ S.

**(a) T.** The intersection of the two normal cones is a convex cone C containing the line Rn. Either C = Rn and T = {±rn}, or T is a union of
half great circles joining rn to −rn. In both cases every component of T contains rn or −rn.

**(b) ±rn are in the closure of S \ T.** For small t > 0 put x = t(e₁ + e₂) ± zn with z > 0. Its nearest points on I and J are t(1 + e₁·e₂)e₁ and
t(1 + e₁·e₂)e₂. By symmetry d_I(x) = d_J(x), and z = z(t) can be chosen so that both equal r. These points are in S. They are not in T, because
their nearest points are not 0. They tend to ±rn as t → 0. (Here e₁ + e₂ ≠ 0, as I and J are not collinear.)

**(c) Points of S \ T are stable.** Let x ∈ S \ T. If u = v, then by (F1) a = b = 0 and x ∈ T, a contradiction. If u = −v, then by (F2)
dist(I, J) = 2r > 0, a contradiction. So u, v are linearly independent. By the implicit function theorem, for J_ε = J + εn and all small ε > 0
there is a point x_ε with d_I(x_ε) = d_{J_ε}(x_ε) = r and x_ε → x.

**(d) Limit.** J_ε is disjoint from I, so S_ε = {d_I = d_{J_ε} = r} is connected by Section 1, and nonempty for small ε by (b) and (c). Let S₊ be a
Hausdorff limit of S_ε along a sequence ε → 0. It is compact and connected, as a limit of compact connected sets. By continuity S₊ ⊂ S, and by (c)
S \ T ⊂ S₊. Hence S = S₊ ∪ T. By (b) ±rn ∈ S₊, so by (a) every component of T meets S₊. So S is connected. ∎

## 3. I and J meet and are collinear

If I = J, then S = ∂K is connected; this covers length 0. Otherwise, in cylindrical coordinates (ρ, z) about the common line, I = {0 ≤ z ≤ l} and
J = {s ≤ z ≤ s + l} with 0 < s ≤ l. (Equal lengths are used here.) A point of S has
(z − l)₊² + (−z)₊² = (z − s − l)₊² + (s − z)₊².
For z > l the left side is (z − l)², which is larger than the right side (z − s − l)₊². For z < 0 the right side is (s − z)² > z², the left side. For
0 ≤ z ≤ l the left side is 0, so z ≥ s. So S = {ρ = r, s ≤ z ≤ l}, a circle or a cylindrical band, which is connected. ∎

## Steps to check most carefully

1. Section 1: the flow argument and the connectedness of E \ M.
2. Section 2(d): S is recovered from one limit S₊ together with the tangency set T, which can be two-dimensional when 0 is an end of both segments.
3. The use of the same radius r for both bodies. It is essential: E does not depend on r, and S is a level set of one function on E.

## Numerical check (evidence only)

`check_sausage.py 2 3000 0.004`: 3000 random placements for each of 11 lengths between 0.1 and 5 (radius 1). No robust second component was found
in ∂K ∩ L or in ∂K \ int L. A first run without the tolerance η reported spurious components; they are thin necks near tangency, below the grid resolution.
