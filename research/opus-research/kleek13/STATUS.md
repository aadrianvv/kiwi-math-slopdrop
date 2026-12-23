# Klee K13 (Valentine): unique minimal convex sets of visibility -- STATUS

AI-generated research draft, not peer reviewed.

**Verdict: DISPROVED for every n >= 27** (PROOF.md, Theorem 1), for arbitrary and for closed convex sets of visibility.
n = 2 is true (Valentine 1953). **3 <= n <= 26 is open** as far as this work goes.

## Source (Klee 1960, printed p. 37, retyped edition), verbatim
https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=41

> PROBLEM: Suppose X is a compact subset of E^n such that each point of X lies in a unique minimal convex set of
> visibility. Must X include a point of visibility?
>
> We say that a point of X is visible (in X) from the point p of X provided X contains the entire segment [x, p]. The
> point p is a point of visibility of X provided each point of X is visible from p. (Alternatively, we say that X is
> starshaped from p.) A set of visibility is a subset V of X such that each point of X is visible from some point of V.
> If we denote by U_x the family of all convex sets of visibility which contain the point x, the above problem asks
> whether X must be starshaped from some point if for each point x of X there is a unique member of U_x which contains no
> other member of U_x. The problem is mentioned in [7] by Valentine, who established an affirmative answer for n = 2 and
> obtained some related results in the n-dimensional case.

## Reading
Settled by the text: minimal = minimal in U_x (among those containing x). Klee does not say "closed"; both versions are treated.

## Files
- PROOF.md: counterexample in R^27 with full proof; Theorem 2, a positive result when countably many closed convex sets of
  visibility cover X (closed reading).
- verify.py: exact check of two identities and the constants, random tests of the inequalities.

## Correction
An earlier version of this file said that the answer is yes in all dimensions for finite unions of convex sets. That is NOT proved:
a set of visibility may be spread over several pieces, and the argument needs it inside one convex subset of X. Only Theorem 2 stands.

## Dead ends (for work on lower dimensions)
- Graph of z = s.b over a convex D in R^k x R^k (dimension 2k+1). Fibres can be made sets of visibility, but slightly tilted null
  k-planes near a fibre are then also sets of visibility (worked out for k = 2, sketched for k = 3), so uniqueness fails.
  This is why the product z = (matrix)(vector) with at least two rows is used.
- Same graph with a 2x2 matrix b, or s in R^2: if the support values on rank-one matrices do not depend on s, there is always a
  transversal convex set of visibility. Linear programs over polynomial families (degree <= 9, floating point) found no example
  with variable support values; not a proof of impossibility.
- An extra fibre coordinate not coupled to z does not help: a transversal can use it freely.
- R^27 is not optimised. The 6 rows are used only so that a vector outside a 5-dimensional space exists (PROOF.md, 4.4).
  With 3 rows the same scheme would live in R^15; Section 4.5 would then need a new argument. Not attempted in full.

## Not reached / not done
- Valentine, Proc. AMS 4 (1953) 917-921: ams.org answered 403 to an automated request (sent to a mistyped article address); not pursued.
  So his planar proof was not read, and it was not reconstructed; where it uses n = 2 is not identified.
- Literature searched: web (general, and restricted to hexagonmath.org), OpenAlex (14 works citing Valentine 1953), Zenodo, and the
  2020 survey "Starshaped sets" (lists the higher-dimensional problem as open). No solution found. The zbMATH API returned no usable (JSON) answer, so zbMATH was not searched.
