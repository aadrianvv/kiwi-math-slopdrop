> **Historical milestone (dimension 3):** Retained as a stepping stone to the all-dimension theorem in [`../PROOF.md`](../PROOF.md). The concluding *"What remains"* note below about arbitrary dimension is superseded by [`../PROOF.md`](../PROOF.md).

# All period sequences of convex rational three-polytopes
Private proof draft | 5 December 2026 | Part of the full convex realization question

**Theorem.** For arbitrary positive integers p0,p1,p2 there is a convex rational 3-polytope with Ehrhart coefficient period sequence (p0,p1,p2,1). The periods need not divide one another. Together with the known polygon result, this settles the realization question through dimension three in draft; the question in arbitrary dimension remains open here.

Use 07's convex polytope with period p2 in degree two and no other nonconstant coefficient, and the convex grafting lemma of 07e. Dilations used below may always be taken congruent to 1 modulo p0 p1 p2; they preserve periods and preserve the entire degree-zero coefficient, though they scale higher coefficients by positive constants.

## 1. Two smooth lattice corners without changing the periodic parts

For p2≥2 use the 3-dimensional instance of 07, with q=p2²−p2+1 and c=2q+2, and coordinates (x,y,z). In y>0 it agrees with the pentagon times [0,c]. The points (q−1,1,0) and (q−1,1,c) are integral simple vertices. At either, the primitive facet normals for x+y=q and the relevant z endpoint have primitive cross product, so they span a saturated rank-two lattice. At least eight integral vertices are present: these two, their reflections across x=0 on the upper part, and the four junction corners (-q-1,-1,0), (q+1,-1,c), (q,0,0), (-q,0,c). The junction corners are the strict changes of slope at z=0/c in the hull of 07, or can be checked directly from the stated W and V inequalities. For p2=1 take a lattice cube, whose vertices are already smooth.

A simple lattice vertex with two such saturated facet normals can be replaced locally by a lattice corner that is smooth. Let e be the primitive inward edge direction where the two facets meet; their cross product is ±e. Choose an integral form m with m(e)=1. Add sufficiently large positive multiples of the two inward facet normals annihilating e so that m is positive on the other two primitive edge rays as well. Truncate a small initial portion of the cone by m(x)=H measured from the vertex, with H a positive multiple of all its values on the primitive edge rays. After a sufficiently large integral dilation with the same residue constraints, this is local and both the truncated-away simplex and its cut facet are integral. Thus the Ehrhart change is polynomial. The vertex of the new facet on the ray e has primitive normal determinant ±1 with the two old supporting normals (since m(e)=1), so its tangent cone is a unimodular orthant. Perform this surgery independently at the two listed corners; the other original lattice vertices are retained.

## 2. Make degree one periodic with two local cuts

There is nothing to do here if p=p1=1. Otherwise, at each of the two smooth vertices use integer coordinates in its tangent orthant. Cut off the part x1+p x2+p x3<M, with M=1 at the first and M=p−1 at the second, after a further large common integral dilation, so both alterations lie wholly inside their local tangent cones. Use the closed halfspace ≥M for the remaining polytope; the boundary of the cut is retained. The change in the Ehrhart count is the subtraction of D_p(Mk), where

```math
D_p(k) = \sum_{j=0}^{\lfloor k/p\rfloor} (j+1)(k-pj).
```

Indeed, with x2+x3=j, there are j+1 choices of (x2,x3) and k−pj nonnegative integer values of x1 satisfying the strict cut. Write u={k/p}. Summing the polynomial in j gives

```math
D_p(k)= k^3/(6p^2)+k^2/(2p)+ k(1/3+u(1-u)/2) \\
+p(2u/3-u^2+u^3/3).
```

The degree-two coefficient is constant. In the two phases of M, the fraction u is complemented at nonzero residues and remains zero at multiples of p. Thus the total subtracted contribution in degree one, modulo constants, is p·u(1−u)/2, of least period p. In degree zero the two phases together subtract p·u(1−u), using the explicit cubic expression. This unwanted lower-degree effect will be canceled, not just allowed to have period dividing p0.

## 3. Exact cancellation in degree zero

For a lattice (d−1)-polytope F with origin a vertex, let Q(F) in dimension d be the pyramid with base F at height zero and apex at height 1/p over the origin. Its lattice count at scale k is the sum of L_F(k−ph) over h=0,…,floor(k/p). This follows by slicing at integer heights; the factor k−ph is an integer. In particular only the constant coefficient has nonconstant periodic part.

In dimension 3 use F the unit square, so L_F(t)=t²+2t+1. In dimension 2 use F the unit lattice segment, so L_F(t)=t+1. If L_F(t)=A t²+B t+1 (A is zero for the segment), summing the quadratic as above gives the following normalized degree-zero term (subtract its value at u=0):

```math
A p^2(-u/6+u^2/2-u^3/3) + (Bp/2) u(1-u) - u.
```

The odd-in-complement A term cancels under the same two phases M=1,p−1. The sum of the two normalized terms is Bp u(1−u)−1_{u≠0}. Thus the square and segment pyramids' paired contributions differ by precisely p u(1−u), since their B's differ by 1. The indicator terms cancel identically.

The two positive square-pyramid copies (the second uniformly dilated by p−1) are 3-dimensional strict caps with integral bases, and can be added by convex grafting. For the two negative segment-pyramid copies, use the *three-dimensional coordinate pyramid over the complementary McAllister–Rochais pentagon P_p*. Their planar P_p has Ehrhart function congruent to minus that of the rational segment ell. Unit coordinate pyramiding preserves equality modulo polynomials (it multiplies the generating series by 1/(1-z)), so the 3-dimensional pyramid over P_p supplies precisely minus the perturbation of the 2-dimensional pyramid over ell. The latter is lattice-congruent to the segment-base pyramid above. Precisely one unit pyramid on each side is used; their ambient dimensions differ, but their periodic functions agree up to sign.

The 3-dimensional pyramid over P_p qualifies as a strict cap along its integral triangular base at y=0. In coordinates (x,y,w), the nonbase inequalities are w≥0,

```math
|x| \le q(1-w)-y, \\
|x| \le b (q(1-w)/p-y), \qquad b=(q-1)/(q/p-1)>0 .
```

The direction (0,−1,epsilon) makes all these inequalities strictly more permissive for 0<epsilon<min(1/q,p/q); y≥0 is the omitted base constraint. Lattice-base pyramids also strictly open inward along their base, along a line from apex through a relative interior base point. All four grafts can therefore be made without losing convexity. Any interim dilations congruent to 1 modulo p leave each already installed constant coefficient unchanged. The four grafts exactly cancel the degree-zero correction from the corner cuts and introduce no nonconstant coefficient in another degree.

## 4. Set degree zero to p0

If p0=1 we are done. Otherwise attach a lattice-unimodular triangle-base pyramid of height 1/p0 by 07e. Its series is 1/[(1-z)^3(1-z^p0)]. Away from 1 the poles are simple and a primitive p0-th root is a genuine pole, so exactly its constant coefficient becomes nonconstant, with least period p0. In particular nothing can cancel it since the old constant coefficient has period one.

There are at least six reserves of the original integral vertices after the two initial corner operations. Four correction grafts and the one final graft can use five distinct reserves; at each step all unused vertices remain extreme because the grafting construction is contained in the old polytope after dilation and retains those vertices. When p1=1 the corner surgeries and correction grafts are unnecessary. This finishes the construction.

**What remains.** This is the first dimension allowing two independent positive-degree periods, and there is no divisibility assumption in dimension three. Arbitrary dimension is not settled: in the higher-dimensional corner formula deeper periodic coefficients require further coupled cancellations. This draft uses the existing complementary pentagon identity but makes all gluing convex by the new grafting lemma. No priority claim is made.
