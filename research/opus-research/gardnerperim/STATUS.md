# Status: DISPROVED (see PROOF.md)
AI-generated research draft, not peer reviewed. Gardner, Geometric Tomography, Problem 7.6: the answer is no.
PROOF.md contains the full argument; check_sign.py and check_galerkin.py are floating-point sanity checks only.

Notes for a reader or successor
- Spheroids alone do not work: their mode-4 determinant keeps one sign (small Galerkin truncations suggest otherwise; that is an artefact).
- Modes 2 and 3 have a 1x1 determinant whose sign for long bodies is fixed by T_m near C=0, so mode 4 is the first useful one.
- An explicit pair is not given. A body with a flat equatorial zone and aspect about 13 is where the crossing was seen numerically.
- Earlier notes in research/major-open-problems-2026-12-16/geometry (local, generic and body-of-revolution uniqueness) are not contradicted and not used.
