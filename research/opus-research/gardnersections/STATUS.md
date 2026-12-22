# Status: IN PROGRESS (AI-generated research draft, not peer reviewed)
Exact list of versions found: A. Rusu, thesis 2008 (people.math.sc.edu/howard/Theses/rusu.pdf), quotes Gardner's text and states
"Conjecture 1: K1,K2 in C^n, 1<=i<=k-1<=n-2, V_i(K1∩P)=V_i(K2∩P) for all P in Gr_k(R^n) => K1=K2"; Conjecture 2: K2=ball, i=k-1.
Gardner's own second sentence: "If the answer is positive, is the natural generalization to starlike bodies in R^n true?"
Update v3 (Sept 2026): "in all its versions, is still open". No newer solution found (arXiv, Zenodo, hexagonmath, web).
Target: k=n-1, all n>=4, i as many as possible in 1..n-2, by bifurcation (method of gardnerperim/PROOF.md).
Findings so far:
- linearisation of V_i of sections = weighted Funk transform, weight sigma_{n-1-i}(kappa)<x,n>; same triangular reduction, dim N = m/2 in mode m.
- i=1 (mean width): kernel decays like u^-2 as in R^3 => long-body asymptotics should transfer.
- i>=2: kernel u^{(i-3)/2} at infinity; limit a->infinity is a fixed Mellin convolution independent of the body: need another sign mechanism.
- i=1 proof plan (all n>=4), simpler than gardnerperim Section 7: compare ball with a long cylinder (half length l) with caps, plus slight side
  curvature eta concentrated near the equator, total slope ~ l^-2. For j=n-2 weight, in the variable y=z^2, zeta=1/sigma^2 the equation of N is the exact
  convolution k(u)=u^{(n-4)/2}(1+u)^{-n/2} times P_4(sqrt(y/zeta)). Mode 4: T h_j ~ l^-2 (A_j + p^2 B_j), A_j=int eta h_j, B_j=int h_j; D ~ -A_2 * Gram.
  Orientation from the Wronskian of the Laplace-side ODE (W = const * khat^6 : no sign change). Ball sign is negative.
- general principle: D[K]=det of <psi*_i, T psi_j> with N and N* normalised by Taylor coefficients at equator/pole; any two bodies of opposite sign suffice.
- numerics: mode 2 never changes sign; mode 4 changes for i=1 (flat side, long); for i>=2 no sign change found so far (search running).
- (correction) earlier apparent sign changes for i>=2 were artefacts of a bad orientation normalisation; with exact Taylor orientation no
  convincing sign change is found for i>=2 (random search). For i=1, family q=1-theta t^4(cutoff) changes sign at theta -> n/6 (prediction 12 theta - 2n), n=3..6 checked.
- explicit limits for i>=2 (long body, coin-like cylinder) all give the ball's sign (Cauchy determinant computation).
NOW WRITING: PROOF.md for i=1 (mean width of central hyperplane sections), all n>=4, mode 4.
