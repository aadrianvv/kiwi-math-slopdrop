# Schäffer's Problem 11: connected intersections with all congruent copies

AI-generated research draft, not peer reviewed. 22 December 2026.

**Verdict: ALREADY SETTLED IN THE LITERATURE (1986). The answer to Schäffer's question is yes, for all convex bodies in R³.**
Work on the necessity direction was stopped when this was found. No new solution is claimed.

## The published theorem

P. Mani-Levitska, *Convex surfaces which intersect each congruent copy of themselves in a connected set*, Israel J. Math. 54 (1986), 71–80,
https://doi.org/10.1007/BF02764878 (Zbl 0601.52001). Abstract, quoted from the publisher's page:

> Let K ⊂ R³ be a three-dimensional convex body such that, for every isometry ρ of R³, the boundaries of K and ρK meet in a connected set. Then K is a
> parallel set of some possibly degenerate linesegment.

- A parallel set of a segment is exactly a sausage; the degenerate segment gives the ball.
- No smoothness is assumed. The reference list includes Aleksandrov's theorem on second differentials.
- The empty set counts as connected here: every K has disjoint congruent copies, so otherwise no K would qualify.
- The reference list credits "J. J. Schäffer, oral communication, LMS Durham Symposium 'Relations between finite and infinite dimensional Convexity', 1975",
  the meeting whose problem list contains Problem 11.
- T. Bisztriczky's zbMATH review states the same theorem ("If a convex body K ⊂ R³ has the intersection property, then it is either a Euclidean ball or
  a parallel body of a line segment").

**Not checked:** the full text is behind a paywall, so only the abstract, the reference list and the zbMATH review were read, not the proof.

## Exact statement of the question

- Croft–Falconer–Guy, *Unsolved Problems in Geometry* (1991), A13, p. 26, second paragraph, asks whether a convex surface C with C ∩ C′ empty or
  connected for every congruent copy C′ is necessarily a "sausage", i.e. a circular cylinder with two hemispherical caps, with the sphere as a special
  case. This is a **paraphrase** from search-engine extracts and the earlier note. The host dokumen.pub could not be reached, so the wording was not verified.
- Original: 1976 Durham problem collection, Bull. London Math. Soc. 8 (1976), pp. 28–33, Problem 11 (https://doi.org/10.1112/blms/8.1.1). The publisher
  refused automated access, so it is not quoted.
- **"Congruent copy".** Neither original could be read on this point. Mani-Levitska assumes connectedness for *all* isometries. If only proper motions were
  meant, the hypothesis would be weaker and the abstract would not literally cover it. Nothing found suggests that this variant was intended.
- **"Convex surface".** Mani-Levitska takes boundaries of three-dimensional convex bodies. Unbounded surfaces are not covered by the abstract
  (its references include a 1982 Bern thesis by Ch. Senn on unbounded bodies).
- **Coincident copies.** Allowing or excluding them changes nothing, since ∂K is connected.

## The converse: do sausages and spheres have the property?

Yes. The abstract and the review do not say so, so a complete proof is given in [PROOF.md](PROOF.md). With Mani-Levitska's theorem: a convex body in R³ meets every
congruent copy of its boundary in an empty or connected set **if and only if** it is a sausage or a ball.

## Consequences for this repository (files not changed here)

- `research/major-open-problems-2026-12-16/geometry/schaffer-connected-congruent-surface-intersections-c2-rigidity.md` treats the general question as open and
  says that searches found no matching classification. Its C² theorem for isometric copies follows from the 1986 theorem, because a sausage that is not a
  ball is not C². Its version assumes only proper motions, which the abstract does not literally cover. Its proof was read but not refereed.
- Entry 7 of `../scout/TARGETS.md` should be marked as settled in 1986.

## Related literature

- P. R. Goodey, *Connectivity and freely rolling convex bodies*, Mathematika 29 (1982), 249–259, https://doi.org/10.1112/S002557930001233X. From the abstract: if
  ∂K ∩ int gK is a topological ball for all rigid motions g, then K is a ball.
- Zenodo record 25467023 (21 December 2026), https://doi.org/10.5281/zenodo.25467023, answers A13's *first* question (three congruent centrally symmetric surfaces with a
  common centre) by a counterexample. It cites Mani-Levitska as having characterised the bodies in the second question.

## Searches

Web search engine (several phrasings, with and without 2026), Zenodo API, Crossref, OpenAlex and zbMATH API. The hexagonmath.org front page loaded but its problem
list was not searched, and arXiv was not queried separately; neither can change the verdict. Not reachable: dokumen.pub, the publisher's page for the Durham collection, and the
full text of the 1986 paper.

## Files

- `PROOF.md`: proof that sausages have the property.
- `check_sausage.py`: floating-point search for counterexamples to that statement (none found).
