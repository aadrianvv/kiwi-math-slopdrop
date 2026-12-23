# Klee K13 (Valentine): unique minimal convex sets of visibility -- STATUS

AI-generated research draft, not peer reviewed. Verdict so far: NOT SOLVED (work in progress).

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
Settled by the text: minimal means minimal in U_x (among those containing x), not globally minimal.
One ambiguity remains: members of U_x closed, or arbitrary convex sets. Both are to be treated.

## Results so far (to be written out)
1. U = compact convex sets of visibility. Under the hypothesis two members of U that meet have intersection in U.
2. If V, V' in U are disjoint and lie in one convex subset of X, separate them by a hyperplane H, take z in H on a segment
   [v,v']. conv(z,V) and conv(z,V') meet only in z, so {z} is in U: X is starshaped.
3. Hence: YES in every dimension if X is a finite union of convex sets. (Counterexamples cannot be finite unions.)
4. Candidate counterexamples: X = graph of z = s.b over a convex D in R^k x R^k. p, q see each other iff
   (s-s').(b-b') = 0. V_s = the fibre of D over s. V_s is a set of visibility for all s iff the support function
   h(s,u) of the fibre is constant along lines of direction u. Need no "transversal" b = b0 + K s (K antisymmetric).
   k=2 looks obstructed; trying k=3 (R^7), Q a regular tetrahedron with a Klein four-group symmetry.

## Not reached
Valentine, Proc. AMS 4 (1953) 917-921: ams.org answered 403 to automated access; not pursued.
