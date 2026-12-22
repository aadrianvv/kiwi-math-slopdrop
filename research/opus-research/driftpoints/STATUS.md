# STATUS - driftpoints

AI-generated research draft, not peer reviewed. Full argument: PROOF.md.

**Source.** Moerters-Peres, *Brownian Motion*, Selected Open Problem 1(d), p. 383
(https://www.mi.uni-koeln.de/~moerters/book/book.pdf): characterise the f in C([0,1],R^4) for which B+f has no double points.

**Verdict.** SOLVED for the modulus-of-continuity version (written proof on both sides, awaiting an independent referee).
For individual f only the energy criterion of Section 1 is given, so the literal "characterise f" is not claimed beyond that.

**Result.** omega(h)=sqrt(h)L(h), L nonincreasing.
- int_0 L^-5 dh/h < infinity: some drift of modulus C*omega (any C>0) gives infinitely many double points a.s.
- int_0 L^-5 dh/h = infinity, omega nondecreasing near 0 and L(h^2)<=C0 L(h): no drift of modulus C*omega gives double points.
- For L=(log e/h)^p the critical exponent is p=1/5, and p=1/5 is harmless. (Before: harmless p<=1/8, harmful p>1/4.)

**Steps most likely to be wrong (check these first).**
1. Lemma 3: absorbing the near-diagonal pairs (weights 4^-2i against the loss factor 4^i), and the a priori bound Lemma 2.
2. Lemma 7: the base point is chosen with density D^2, which cancels D^2 in the threshold; the state at every level is a function of
   the top choice (x0,a_R), and costs are summed over all time cells a'.
3. Lemma 9 and Proposition 11: lateral control of times, and the stopping rule. The geometric thresholds eps_r avoid a log L loss,
   which would spoil the exact test but not the value p_c=1/5.
External input: Khoshnevisan-Xiao, arXiv:0706.4164, Theorem 1.1 (used only for "hitting implies finite energy").

**Checked.** Problem wording and the Khoshnevisan-Xiao statement and definitions read in the sources. Whole proof reread once by its author against
constants, end scales, and quantifier order (kappa, then eps, then eta, then r1). Consistent with Peres-Sousi (L constant).
`peano_check.py` (numerical, not part of the proof): one-arm cost * L^3 = 14.9, 33.3, 40.0, 40.1 for L=3,9,27,81, i.e. order L^-3 as used.
The lower bound has no numerical check. No independent review yet.

**Not claimed.** Irregular L in the negative part; other dimensions; a novelty guarantee (web searches found no earlier modulus test, but were not exhaustive).

**Dead ends.** Isoperimetric (Modica-Mortola) argument for the lower bound: fine-scale overlaps of far time sheets are not controlled by the energy.
Requiring a unique time sheet at each point: works but loses a factor log L. Hard dyadic time cells: tails (tau/h)^1 are not absorbable, smooth cells give (tau/h)^2.
Single-scale label smoothness: gives only L^-6 per scale.
