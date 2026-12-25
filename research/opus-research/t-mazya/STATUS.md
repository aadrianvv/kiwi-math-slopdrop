# Territory: Maz'ya's 2018 list. Survey and status

AI-generated research draft, not peer reviewed. Source: https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf
Numbering by section (Problem k in the bibliographic counting: §3.1 = 1, ..., §7.8 = 62, ..., §10.4 = 75).

## Shortlist (first pass; literature check pending)
- §6.6 (52), lower Phragmen-Lindelof bound for the p-Laplacian: idea. Flux F(r) through spheres of a subsolution is
  monotone; the absorbed measure in a ring is >= c u^{p-1} cap(ring \ Omega) by the Kilpelainen-Maly potential estimate. 
  The printed L^p normalisation fails for the punctured ball (missing r^{n/p}); sup or mean normalisation is right.
- §5.23 (44), maximum principle for Lame with 1/2 < nu < 1: idea for a disproof. 2nu-1 in (0,1) is the range of Cosserat
  eigenvalues; at nu = 3/4 the Dirichlet problem is not elliptic.
- §3.1 (1), P_alpha <= C Per^{(n-alpha)/(n-1)}: n = 2 follows from a Croke-type chord argument with the disc extremal; n >= 3 unclear.
- §5.15 (36), Hopf lemma under square-Dini condition: should follow from the Kozlov-Maz'ya asymptotic formula.
- §6.5 (51), positive p-harmonic functions in a cone: scaling + strong comparison for smooth cones; probably known.
- §7.1 (55), parabolic dichotomy: with bounded data every solution decays (sandwich); the second alternative seems empty.
- §5.24 (45), traction problem, non-graph cones: test thin conical plates numerically for exponents in (-1/2,0).
- §8.1 (63), Stokes in polyhedra: energy decay by induction on strata; technical.
- §3.7 (7): small boundary patches give c_n > 2 n v_n already; optimum looks non-explicit. No idea.

## Literature check (25 Dec 2026)
- §3.1 is taken: arXiv:2609.14513 and 2609.19052 (n = 2), 2612.14454 (n = 3), 2612.22544 (general). Dropped.
- §3.5: L^{k,p} density in planar simply connected domains (Nandi-Rajala-Schultz) appears to settle it; from memory, not opened.
- §5.1: Maz'ya's Phi-inequalities (Stolyarov and others; arXiv:2609.12755) cover it.
- §6.5: Gkikas-Veron (arXiv:1704.01037) prove uniqueness of separable solutions in Lipschitz cones; the general uniqueness was not checked.
- §7.2: preprints.org 202606.1540 has a counterexample to a one-set condition.
- §6.6: only the literal display was refuted (preprints.org 202606.1541); the normalised nonlinear statement was still open.

## Result
- §6.6 (Problem 52): solved in the normalisation of the 1967 linear theorem. See ../mazya52/PROOF.md.

## Next candidates, not yet worked on
§5.23 (Lame, 1/2 < nu < 1: Cosserat eigenvalues / nu = 3/4), §5.15 (Kozlov-Maz'ya formula), §7.1, §5.24.

- §5.23 (Problem 44): disproved for every nu in (1/2,1). See ../mazya44/PROOF.md. mazya52 was refereed (see its remarks).
- Remaining candidates: §5.15, §7.1, §5.24.

## Note on §5.23 (Problem 44): misprint or narrower class?
Not known. What can be said: the list prints "where nu < 1", "holds provided nu <= 1/2", "The proof fails for nu > 1/2" and "under the assumption 1/2 < nu < 1", so the range is
stated consistently three times. Dindos-Maz'ya (arXiv:1007.5495) treat only nu <= 1/2. The strongly elliptic range beyond Stokes is nu > 1 (1/(1-2nu) > -1), which the list excludes. §5.21 of the same list
does impose alpha > -1. No erratum was looked for beyond the web searches listed in mazya44/PROOF.md.

- §5.15 (Problem 36): solved with (5.15) read as "bounded above"; a corollary of the Kozlov-Maz'ya formula, which is also reproved. See ../mazya36/PROOF.md.
- Remaining candidates: §7.1, §5.24.
