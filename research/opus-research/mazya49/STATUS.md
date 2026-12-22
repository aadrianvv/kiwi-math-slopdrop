# mazya49: status

**AI-generated research draft. Not peer reviewed.** Verdict: **PARTIAL** (see PROOF.md for statements and proofs).

Source: Maz'ya 2018, section 6.3 (p. 26 of the author PDF): describe the asymptotics of solutions of the Neumann problem for
Δu + (quadratic form in Du) = 0 at an angle, without positivity of the form.

## Proved
1. The bound r|Du| <= C is false for indefinite constant Q. For each omega in (pi/2, 2pi], including omega = pi, there is an open set of Q
   with a solution behaving like s1 log(1/r) on one side of a null ray and s2 log(1/r), s2 > s1, on the other; max r|Du| >= c log^2(1/r).
   For omega <= pi/2 no solution pair (s1,s2) of this kind exists (this does NOT prove the bound there).
2. r|Du| bounded <=> oscillation on dyadic annuli bounded (bounded measurable coefficients). Automatic if Q(O) is definite.
3. Under that condition: complete classification for Q(x) = Q0 + O(r^alpha), with existence of each type.

## Open (exact gap)
- Classification of all solutions with unbounded dyadic oscillation. Needed: a proof that |Du| stays bounded in (t,theta) away from the null
  rays, and then an analysis of one or several layers. Heuristic (unproved): where |Du| is large, Du is a null vector e of Q and is constant
  along lines e.x = const; the drift 2QDu points into every side layer and interface layer, so going backwards a line must leave the
  neighbourhood of O, where Du is bounded, unless it passes through O. This suggests that large gradients occur only at null rays.
- Obstruction to a compactness proof: for indefinite Q entire solutions with bounded gradient are not constant, e.g. linear functions with
  null gradient, and log cosh(Mx) - log cosh(My) for Q = diag(1,-1). The latter is a Neumann solution in the quarter plane for every M, so no
  bound on r|Du| can be uniform over solutions; it can only be a limit statement.
- Semidefinite Q != 0: is the bound automatic? Not settled here. Sharp set of (Q, omega): not settled.
- Theorem A for variable Q(x): expected (the perturbation is exponentially small in t) but not written out, because v1, v2 blow up at the ray.

## Dead ends
- Barriers with constant slope: finite supersolutions s t + phi(theta) exist only for s below s2 in the main case, so they do not bound u from
  above. The barrier must have a slowly growing peak (width eps(t) = t^(-3/2)).
- The cylinder lemma with an exponentially small right side and arbitrary bounded drift looks false in general, so B(ii) goes through
  entire solutions and one-directional connecting orbits instead.

## Literature search (22 December 2026)
OpenAlex: the 12 works citing Kozlov-Maz'ya 1999 and the 59 citing the 2018 survey (titles read); Crossref; zbMATH Open; Zenodo API; arXiv API
(Riccati with Neumann and corner / Maz'ya: no hits); general web; web search restricted to hexagonmath.org, zenodo.org, preprints.org.
No solution of this problem found. Only related recent item: preprints.org 202606.1958 (Problem 54, Dirichlet, positive coefficients).
A 2026 title "Positive solutions of power equations in planar corner domains" concerns, by its title, the next problem (6.4); not opened.
Not reached: the text of Kozlov-Maz'ya 1999 (CiteSeerX redirects to web.archive.org, which is blocked here); hexagonmath.org was not browsed directly.

## Files and commands (floating point illustrations only; run in this folder with numpy/scipy)
- slopes.py: slopes as roots of the integrals in 4.1 (it does not check |zeta| < pi/2).
- check_barrier.py -> check_barrier.out (under 2 minutes).
- numeric_layer.py 16 -> numeric_layer.out (about 20 s, about 2 GB address space).
