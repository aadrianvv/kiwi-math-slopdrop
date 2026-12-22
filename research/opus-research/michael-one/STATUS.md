# Status: deficiency one, nonseparable Y (Michael's Question 3.2 / Problem 395)

*AI-generated research draft, not peer reviewed.* Proofs and source: `PROOF.md`.

**Verdict: PARTIAL.** For constant finite deficiency the answer is YES if X is Lindelöf (in particular compact) or locally compact paracompact, for every infinite-dimensional
Banach space Y; also whenever L(X) < dens Y, and for separable Y. This supersedes the routes in `../michael/STATUS.md` for compact X.
**Open:** paracompact X with Y nonseparable, dens Y ≤ L(X), and X not covered by Corollary 2 (typical test case: X metrizable, nowhere locally separable, not a C-space; Y = l_2(ω_1)).

## The remaining gap, precisely

The proof uses one closed subspace V_t with dens V_t < dens Y that contains all values of the earlier selections s_j (j < t). Only then is G_t = {s_t ∉ V_t} open.
If s_j(X) is dense in a subspace of finite codimension, there is no room left. Tried:

* *Selections s_j with small range.* Take s_j near the constant-coefficient vector w − U_x(w)v on the chart F(v,m), and 0 far away. Near F(v,m) but off it, making this exact needs a vector q with u_x(q) ≠ 0, where
  u_x may vanish on any prescribed small subspace. So exactness forces large ranges. Approximate selections with range in span(v,w) exist, but then the errors of
  lower terms compete with a top coefficient λ_t that can be arbitrarily small (the usual C-space difficulty).
* *Subspaces depending on x.* Every selection s has a σ-locally finite family 𝒜 of pairs (A,v), A closed in X, with s(x) in the separable space V(x) = closed span{v : (A,v) ∈ 𝒜, x ∈ A}. The avoidance on
  charts still works for σ-locally finite families, and the largest-index argument would work pointwise, but {x : s_t(x) ∉ V_t(x)} need not be open.
* *Generic choice when dens Y = ω_1.* One can choose s_t(x) outside span{s_j(x) : j ∈ J} for all finite J ⊂ t at all x with y_r ∉ H_x for some r in a prescribed countable set. The points x that remain bad have H_x containing
  all these y_r, and they can accumulate at points where some s_j vanishes. There the directions of s_j are not controlled.
* *Requiring s_t(x) ∈ V' whenever V' ⊂ H_x* (V' a separable subspace given in advance): impossible in general, since {x : V' ⊂ H_x} can accumulate at points with V' ⊄ H_x.

No counterexample candidate was found for this case. A counterexample must have uncountable Lindelöf number at least dens Y and must not satisfy Corollary 2.

## Routes to a counterexample over compact X (now excluded by the theorem)

* If a compact X has no nowhere-zero selection then every functional in S(Y*) equals ±u_x for some x. For metrizable compact X this forces Y separable. (Not used in the proof; checked only on paper.)
* X = 2^Γ, Y = l_2(Γ) with u_A = 1_A/√|A| for finite A ≠ ∅, and labels e_{L(A)} for infinite A, L(A) depending only on the first countable-stage piece of A that is infinite, gives an l.s.c. field of deficiency one that defeats every
  selection built from fewer than |F| basis vectors. It is not a counterexample (Theorem 1). The version with spheres instead of finite sets needs a labelling of the points without a dominant coordinate with closed label classes, and a Baire-type argument excludes that.
  This failure suggested the proof.

## Literature search (22 December 2026)

* Read: Michael's section on selections (pp. 275–277, all remarks 3.5–3.11); the passage around Theorems 6.16–6.19 and Question 32 in Gutev's survey, arXiv:1805.07638. The question is listed there as open.
  A web search summary claimed that Theorem 6.17 of the survey settles it; it does not (it assumes norm-continuity).
* Text-searched, nothing relevant: Gutev, arXiv:2602.21313 (2026), for "deficien", "avoid", "hyperplane", "codimension".
* Word searches: web, arXiv, OpenAlex, Crossref, zbMATH Open, Zenodo, hexagonmath.org ("Banach hyperplane": 0 works). One zbMATH query (selection, codimension, Banach) returned 404. The Zenodo results were irrelevant, so that check is weak.
* Not read: Michael 1988 and Dranishnikov 1990 in the original, Toruńczyk–West, Dobrowolski–van Mill, *Continuous selections: a guide for avoiding obstacles* (1988, seen only as a zbMATH title). MathSciNet not accessible.
  The priority question about Repovš–Semenov p. 208 discussed in `../michael/PROOF.md` concerns finite codimension; for fixed finite codimension and compact X that printed claim would contradict Theorem 1.
