# Tanner's Conjecture 1, dimension n >= 4, overlapping range: status

*AI-generated research draft, not peer reviewed.*

**Verdict: PARTIAL.** Proved (PROOF.md, verify_d4.py; input: the n = 3 theorem of ../tanner): n = 4 for
0.35 <= b0 <= 0.483, and for simplices with 0 inside for 0.325 <= b0 <= 0.483, where b0 = inradius(regular simplex)/r0.
Also a conditional reduction from dimension n-1 to dimension n.
**Open:** n = 4 for 0.25 < b0 < 0.35 and 0.483 < b0 < sqrt(3/8) = 0.612; n >= 5 for 1/n < b0 < sqrt((n-1)/(2n)).

Everything below is floating point unless it is in PROOF.md.

## Evidence that the conjecture is true for n >= 4
* Second variation of s - kappa v at the regular simplex: positive definite in all symmetry blocks for
  n = 4..10, 12, 15, 20, 30, 50, at 10 values of b0 across the overlapping range each.
* Minimisation over block-symmetric competitors (S_k x S_{n+1-k}), n = 4..8: no violation beyond quadrature error.
* Random 4-simplices (Monte Carlo): no violation.

## Which steps of the n = 3 proof are dimension free
* Lagrangian reduction J(P) = s - kappa v >= J0, decomposition into n+1 cells: dimension free.
* The Cell Theorem is not: for free (b, cell) with constant multipliers it is FALSE for small b0 (rigorous at n = 4,
  b0 = 0.26; numerically for n = 4: b0 < 0.287; n = 5: b0 < about 0.27; n = 6: b0 < about 0.25; also n = 7 at small b0).
  The violating cells are nearly hemispherical with b near 0.
* New replacement: Conjecture 1 in dimension n-1, applied to the gnomonic image of a cell at all radii, reduces the cell
  problem to centred regular cells (PROOF.md, Lemmas 1, 2), if lambda(b0) >= 0.
* 0 not in int P: slicing parallel to a facet with b_i <= 0 (PROOF.md, Lemma 5).

## Obstructions
* Low end. Constant multipliers fail (above). For 0 inside one needs to use that several cells cannot be nearly
  hemispherical at once, e.g. two classes of cells with different area multipliers; not carried out. For 0 not inside, the
  slicing bound fails below b0 = 0.342. A second bound (polar coordinates about the nearest point of P) combined with slicing
  gives, in a floating-point exploration, ratios .9915 (.31), .974 (.32), .955 (.33), .930 (.34) but 1.0014 at .295:
  probably certifiable down to 0.31, not done.
* High end. lambda < 0 for b0 > 0.4835 (n = 4; about 0.42 for n = 5, 0.39 for n = 6). One would need a weighted form of the
  (n-1)-dimensional theorem: c*(excess area outside the cap) >= |lambda|*(deficit of area inside the cap) at equal volume,
  i.e. a quantitative version of the n = 3 theorem.
* n >= 5: Theorem B needs Conjecture 1 in dimension n-1 at all ratios, so a gap at n = 4 blocks the induction.

## Dead ends
* The reflection / Borell-Brascamp-Lieb method of arXiv:2612.06442: the weight 1 - (kappa/2)(1-|x|^2) grows outwards, wrong sign.
* Uniqueness of critical points: many non-regular critical simplices exist already for n = 3.
* Steiner symmetrisation in the chart: fails because the density is negative outside the cap.
* Stronger "shell" version of Lemma 1 (match the shell areas s_P(r) = s_T(r) instead of the volumes, and ask that the matched
  inradius be nondecreasing in r): false for n = 3 (tetrahedra with one facet barely cutting the sphere) and for n = 2. The
  volume-matched version used in PROOF.md is equivalent to Conjecture 1 in dimension n-1.
* Two-level relaxation (links of cells on S^2 with their own multipliers): numerically true for b0 = .3, .35, .45, false at .27.

## Literature
Searched: general web search; arXiv API; hexagonmath.org search; Zenodo; zbMATH Open; Crossref; OpenAlex (works citing
Tanner 1974, W2141527777). No proof or disproof of Conjecture 1 in dimension >= 4 was found.
* arXiv:2612.06442 (Jin, Li, Tan, Wang) proves Conjecture 2 in all dimensions and says that Conjecture 1 is different.
* arXiv:2607.14087 cites Tanner, but not for Conjecture 1.
* B. Basit, Z. Langi, *Discrete isoperimetric problems in spaces of constant curvature*, arXiv:2206.04323: among simplices of
  given inradius (or circumradius) the centred regular one is extremal for integrals of monotone radial functions (their
  Theorem 9). The constraint is on the radius, not on the measure, so it is not the moment theorem needed here. They use
  Fejes Toth's moment lemma on S^2 for tetrahedra in S^3 and state that they could not do the spherical case in higher dimension.
* L. Fejes Toth's moment lemma (as quoted there): cells on S^2 with one common monotone function of the distance. In the n = 3
  Cell Theorem the function depends on the cell through b, and it changes sign, so the lemma does not contain it directly.
* NOT read (paywalled or not online): A. Florian, *Integrale auf konvexen Polyedern*, Period. Math. Hungar. 1 (1971), 243-278
  (only the bibliography was accessible; zbMATH Open, Zbl 0225.52003, has no review text and classifies it under
  three-dimensional polytopes); Fejes Toth, *Lagerungen*; Florian's Handbook chapter (1993); Boroczky Jr., *Finite packing and
  covering*. So it was NOT excluded that the n = 3 Cell Theorem is in Florian 1971. No source seen states a moment theorem for
  simplicial cells of given measure on S^{n-1}, n >= 4.
