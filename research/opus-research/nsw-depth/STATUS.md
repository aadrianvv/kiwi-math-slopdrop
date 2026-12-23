# nsw-depth: maximal halfspace depth of s-concave measures, s <= -1 (working status)

AI-generated research draft, not peer reviewed.

## Source, verbatim

S. Nagy, C. Schuett, E. M. Werner, *Halfspace depth and floating body*, Statistics Surveys 13 (2019) 52-118,
arXiv:1809.10925, Section "Maximal depth of a point". Quoted from the arXiv LaTeX source.

> **Theorem** (label theorem:maximum). The following inequalities hold true:
> (i) For any P in Prob: (1 + sup_{x in R^d} P({x}))/2 >= Pi(P) >= 1/(d+1).
> (ii) For P uniformly distributed on a convex body, 1/2 >= Pi(P) >= (d/(d+1))^d > e^{-1} > 0.367.
> (iii) For an s-concave measure P with -1 < s <= 1, 1/2 >= Pi(P) >= e^{-1} for s = 0, (1/(s+1))^{1/s} otherwise.

> As noted by Gruenbaum (1960, Section 4), the lower bounds in parts (i) and (ii) are sharp. In part (i) it is enough
> to take the uniform distribution in the vertices of a simplex in R^d. For part (ii) one takes the uniform
> distribution on the simplex in R^d.

> **Problem 1.** Are the lower bounds in part (iii) of Theorem [theorem:maximum] sharp? That is, does there exist an
> s-concave probability measure P with equality on the right hand side of [(iii)]?

> The lower bounds in parts (i) and (ii) of Theorem [theorem:maximum] were proved by Neumann (1945) for d=2. In full
> generality, part (ii) was proved independently by Gruenbaum (1960), and Hammer (1960). Part (iii) can be found in
> Caplin and Nalebuff (1991, Proposition 3), see also Bobkov (2010, Theorem 5.2). As discussed by Bobkov (2010), the
> condition s > -1 implies the existence of the expectation E X of X ~ P. Actually, in all three parts of Theorem
> [theorem:maximum] in the proofs it is shown that D(E X; P) is never smaller than the given lower bounds.

> **Problem 2.** Is there a non-trivial lower bound for Pi(P) for all s-concave measures with s <= -1?

"Non-trivial" is not defined in the survey; the bound available for every measure is (i), Pi(P) >= 1/(d+1).
The survey's definition of s-concave allows -infinity <= s, so s = -infinity is included.

## Plan / main idea

Write the density as g^{-(d+a)}, g convex, a = 1/|s|. Then X = Y/T where (T,Y) has density
t^{a-1} exp(-t g(y/t)) / Gamma(d+a) on (0,oo) x R^d, and exp(-t g(y/t)) is log-concave (perspective).
Halfspaces of R^d lift to halfspaces through the origin. a = 1 (s = -1): the lift is log-concave, so Gruenbaum's
1/e applies at the lifted centroid. a < 1: tilt by exp(-lambda t).
s = -infinity: "staged" constructions should show 1/(d+1) cannot be improved.
