# mazya49: status (AI-generated research draft, not peer reviewed)
Source: Maz'ya 2018, section 6.3, author PDF p. 26 (journal p. 27): "Describe the asymptotic behaviour of solutions to (6.3) without
assumption of positivity of the quadratic form (6.4)."  Sector, zero Neumann data, Delta u + Q(x)Du.Du = 0.
Working verdict: PARTIAL. The bound r|Du| <= C is FALSE in general for indefinite constant Q.
Plan (all in log coordinates t=log 1/r, theta):
1. Counterexample: null ray theta0 (C(theta0)=0, C'>0), profiles s1 t+phi1 (left, phi1->+inf) and s2 t+phi2 (right, phi2->-inf), s1<s2.
   They are super/subsolutions; finite barriers through the layer with p=1/h, p(theta0)=eps(t)=t^{-3/2}. Gives u ~ s1 t left, s2 t right,
   sup r|Du| >= c log^2(1/r). Exists for each omega in (pi/2,2pi] for an open set of Q (theta0 near omega, trace>0).
2. Lemma: (1) <=> bounded oscillation on dyadic annuli (doubling + exp(Lambda w) subharmonic Liouville).
3. Classification under (1) for Q(x)=Q(0)+O(r^a).
Open: classification of ALL solutions without (1); semidefinite Q.
