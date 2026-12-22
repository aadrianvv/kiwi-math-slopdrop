# Sylvester–Blaschke random simplex conjecture: status

AI-generated research draft, not peer reviewed.

**Question.** Is S(K) = E|conv(X_0,…,X_d)|/|K| maximised by simplices among convex bodies in R^d? Source: [Campi–Colesanti–Gronchi 1999](https://rendiconti.dmi.units.it/volumi/31/06.pdf). Known for d = 2, open for d ≥ 3.

**Verdict: PARTIAL.** The conjecture is not solved in any dimension d ≥ 3. Searches in December 2026 found no published solution.

**What is proved** (full text in [PROOF.md](PROOF.md)):

* d = 3: S(K) < S(tetrahedron) for every convex body whose affine symmetry group does not embed in that of a tetrahedron. This covers centrally symmetric bodies, bodies with a rotational symmetry of order ≥ 4, and order-3 symmetry with a swap of the two ends of the axis.
* d = 3: S(K) < 1.1365 S(tetrahedron) for every convex body.
* d = 3: S(K) < S(tetrahedron) whenever L_K³ ≤ 0.8799 L_Δ³ (L = isotropic constant), and for every planar body ⊕ segment.
* All d: S(K) < S(Δ) whenever L_K ≤ (1 − 11 log d/d) L_Δ. Bodies of revolution: d ≥ 41.

**Dependency.** The first two results and the revolution result use the October 2026 preprint proving that simplices maximise the isotropic constant. Its proof was not refereed here. The threshold results, the planar body ⊕ segment result and the 11 log d/d result do not use it.

## Where the attack stops

* A counterexample in R³ would need L_K³ > 0.8799 L_Δ³. The missing step is a bound S(K) ≤ S(Δ) in that range. Lemma 1 alone loses a factor up to 1.1365 there, because its extremiser is the ball.
* The isotropic-constant proof has a remainder term, but its coefficients (1/500 and 1/1000) are far too small to force a body with L_K³ > 0.88 L_Δ³ near a tetrahedron. A usable quantitative stability form of that theorem, combined with an explicit radius in the local maximality theorem (`research/sylvester-sharp-local/PROOF.md`), would finish d = 3.
* Writing E|det| as an integral of second-moment determinants over hyperplane cuts of the cone over K (or over plane sections, by Blaschke–Petkantschin) and applying the isotropic theorem to each piece is not sharp: for the tetrahedron itself the pieces are not all simplices (quadrilateral sections, prism-like cuts).
* Adapting the Gaussian-transport proof of the isotropic theorem to the first moment was considered but not carried out. That proof uses an exact covariance identity with no evident analogue for the norm x ↦ E|det(x,Y_2,…)|.
* The earlier notes in `research/major-open-problems-2026-12-16/sylvester*` stop at bodies with homothetic planar sections (computer assisted), the cone inequality for one-relation cones, and an unproved comparison (G) for sections of the 4-simplex. None is used here.
* Bodies of revolution for 4 ≤ d ≤ 40 are missing only because Lemma 3 (lower bound for S(Δ)) is crude. Sharper rigorous lower bounds for S(Δ) in these dimensions should close the gap.

Files: `PROOF.md`, `verify.py` (rigorous numerical checks), `sanity_mc.py` (Monte Carlo sanity check).
