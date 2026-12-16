# Combining the CI fixtures for all sufficiently large degrees

Use the criterion and rounding lemmas of froberg-ci.md with the updated constants below. The successful A certificate is the grade-1201 specialization with a single shift +459 in froberg-a-independent-replay.md, **not** the preliminary grade-1801 attempt in the preliminary grade-1801 attempt. The B and C certificates are in froberg-ci-bc.md, independently replayed in froberg-bc-independent-replay.md, and the accompanying small four-variable pair was checked separately. No result for smaller degrees follows merely from the argument here.

Let P(x)=x⁴−7(x−1)⁴+21(x−2)⁴ and Q(x)=x²−7(x−1)²+21(x−2)². The first positive crossing relevant to the equal-degree seven-form Hilbert function is at a∈(2.6906,2.6907), since 10¹⁶ times P at the two endpoints is respectively 22649202643440 and −7067746461985, and P′(2+y)/4=15y³−15y²−9y+1 decreases on [0,0.70]. In particular

    113/42 < 2.6906 < a < 2.6907 < 70/26.

With T_d the first nonpositive signed coefficient, for d≥2·10⁹ one has

    2.6906d−2.5 < T_d ≤ 2.6907d−1.5.

Indeed below d the coefficients are positive and for d≤t<2d the binomial ratio binom(t+4,4)/binom(t−d+4,4) is greater than 7. For 2d≤t<3d the signed coefficient times 24 equals d⁴P(x)−(5/2)d²Q(x)+135/16 with x=(t+2.5)/d. The quadratic Q is negative on [2,2.6906] by convexity and endpoint values; P is positive there. At t=⌈2.6907d−2.5⌉, x lies in [2.6907,2.70], where P is decreasing, P<−0.0007 and |Q|<100. This gives the upper estimate.

Set e=25116⌊d/50232⌋, D=2e, r=d−D; 25116=lcm(21,13,23,4), so 0≤r≤50231. The three independent fixtures and the four-variable auxiliary pair apply to D. More precisely:

* A scales with q=D/42 from (42,21,109) to degrees ≥113D/42−4.
* B scales with q=D/26 from (26,13,69) to degrees ≤70D/26−1. The base downward persistence requires injectivity of the Koszul boundary up to 70, supplied by the cycle bound 78.
* C scales with q=D/46 from (46,23,45→68) to all source degrees ≤D−1.
* The four-variable six-generator auxiliary pair in froberg-ci.md at (8,4) gives surjectivity in total degrees ≥21D/8−3 and injectivity in total degrees ≤14D/8−1 before raising column degrees.

After degree raises, C holds at source degree 4e−5−d since addition of r gives 4e−5−D=D−5. For the auxiliary surjectivity take degree ≥21D/8−3+6r, with the three-variable power argument applicable since 2d−1≤21D/8−3. This is ≤113D/42−4 for the stated d and bound on r. The auxiliary injectivity remains available through 14D/8−1. Therefore the rounding proof gives A in total degrees ≥113D/42−4+7r, and B in total degrees ≤70D/26−1 (the needed restricted injectivity degrees are ≤70D/26−1−D≤14D/8−1).

Both t=T_d−1 and t=T_d belong to these intervals: after inserting the bounds on T_d it suffices to have

    (2.6906−113/42)D + 0.5 ≥ (7−2.6906)r,
    (70/26−2.6907)D + 0.5 ≥ 2.6907r.

These inequalities already hold at D=2·10⁹−50231 and r=50231. The cutoff is merely a conservative explicit illustration of a sufficiently large d, not practical or close to sharp.

By the finite interpolation criterion, in each of the two critical degrees the general seven degree-d forms have either zero quotient or only Koszul relations. To finish the Hilbert series without relying on a prior four-variable theorem, the Koszul boundary on pairs is generically injective through T_d. To certify this open property, substitute powers x_i↦x_i^{⌊d/2⌋} in the seven quadratic monomials used in the cycle test of froberg-ci.md, then multiply each monomial by x₅^{d−2⌊d/2⌋}. For each cycle of at least three distinct vertices the lcm of the consecutive pair products now has degree ≥6⌊d/2⌋>T_d. The oriented incidence argument gives injectivity. Thus dimension count in any degree ≤T_d gives the signed coefficient as a lower bound for the quotient, attained precisely in the absence of non-Koszul relations (no triple term before 3d). At T_d−1 the bound is positive, so the only-Koszul alternative holds. At T_d either alternative gives quotient zero, including the case of a zero signed coefficient. The property that all relations are Koszul descends successively from T_d−1 by the x_i b=∂w_i argument of froberg-ci.md using injectivity in the degree one further up; vanishing of the quotient ascends by multiplication by the variables. This proves the full prescribed Hilbert series for all d in the stated range, using the three checked rank certificates and supporting lemmas above.

This is the original self-contained cutoff argument. [Independent CI thinning](froberg-ci-thinning.md) gives the smaller sufficient cutoff (1{,}900{,}000).
