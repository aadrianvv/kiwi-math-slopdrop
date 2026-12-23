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

## Status: finished; see PROOF.md

Problem 2 answered (and Problem 1 as a by-product). Finite s <= -1: Pi(P) >= (a/e)^a/Gamma(a) >= 1/(e|s|), a=1/|s|, in every
dimension; >= 1/e for -1 <= s <= 0 (best dimension-free constant). All s <= -1 at once, or s=-infinity: 1/(d+1) is optimal in
every dimension.

Open: exact constants for s < -1; the rate of the dimension-free constant as s -> -infinity.

Leads that did not survive:
* "Cone (Lomax) measure is extremal in each dimension" is false for large d (s=-1: its depth bound tends to 0.446, the sharp
  dimension-free constant is 1/e, approached by simplices). See cone_measure.py / .out.
* "c(s) can be uniform in s": false by the staged construction (PROOF.md, Section 4).
* Using one pair of slices of the lift (chord between two slice centroids) instead of the exponential tilt loses a
  logarithm when T is spread over many scales; the tilt argument avoids this.

Literature searched: arXiv API, OpenAlex (works citing the survey, titles only), Zenodo API, general web search, web search
restricted to hexagonmath.org. No answer found. Closest: arXiv:2507.06759 (barycenter inequality only for s > -1).
Not reached: zbMATH Open API (502); full text of Nagy's 2025 WIREs review 10.1002/wics.70038 (HTTP 403, one attempt);
Bobkov 2010 (not tried). Crossref title search: nothing relevant.

Run: python cone_measure.py; python check_lower_bound.py 0; python staged_example.py (numpy, scipy; about 2 minutes). Outputs in *.out.
