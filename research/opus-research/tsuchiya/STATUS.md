# Tsuchiya's Conjecture 2.6 (sharp lower bounds for Ehrhart coefficients)

*AI-generated research draft. Not peer reviewed.*

**Verdict: SOLVED, see PROOF.md in this directory** (computer-assisted: exact check for d <= 200, ball arithmetic for finitely many scalar inequalities).

This file is the log of the earlier attempt. Its Theorems 1 and 2 are used in PROOF.md, where their proofs are repeated. Proposition 3 and the claims (P), (M1), (M2) are
**not** used; (P), (M1), (M2) remain unproved. What replaced (P): the exact identity (a+s)Q(s)+(a-s-1)Q(s+1) = r int_s^{s+1}Q, applied to the unit chord of
|Q| in the top lobe, gives a good sample without any upper bound for omega_r.

**Source question.** A. Tsuchiya, *Best possible lower bounds on the coefficients of Ehrhart polynomials*,
https://arxiv.org/abs/1501.02138 (v3), Conjecture 2.6: for a lattice polytope P in R^d, d >= 3, and r = 1,...,d-2,

    g_r(P) >= (1/d!) ( (-1)^{d-r} stirl(d+1,r+1) + (d! vol(P) - 1) N_{r,d} ),   best possible for every volume,

N_{r,d} = min{ C^d_{r,i} : ceil((d-1)/2) <= i <= d-2 }, C^d_{r,i} = [z^r](z+i)(z+i-1)...(z+i-d+1).
Tsuchiya proves it for r in {1,2,3,d-3,d-2} and for d-r even, and reports a computer check for d <= 1000.
For d-r odd his Proposition 2.7 gives a sufficient condition, called (T) below: there is t with C_i >= C_{i-1} for
i >= t, and N_{r,d} = min_{i<t} C_i = min_{i<t} (-|C_i|). (Statement rechecked against the PDF.)
No later solution was found (web searches, December 2026; a negative search is not a certificate).

## Notation

n = d+1, a = n/2, centred variable s = y + (d-1)/2, h(s) = Gamma(a+s) Gamma(a-s) for |s| < a. For A(y)=y(y+1)...(y+d-1),
reflection gives A = (1/pi) sin(pi(s-(d-1)/2)) h(s). Put

    H_r(s) = (d/ds)^r [ e^{i pi s} h(s) ],   Q(s) = A^{(r)}/r! = (1/(pi r!)) Im( e^{-i pi (d-1)/2} H_r(s) ).

C^d_{r,i} = Q at s = i-(d-1)/2. Relevant samples: S = {s = (d-1)/2 mod 1, 0 <= s <= (d-1)/2 - 1}.
Write H_r'/H_r = rho_r + i omega_r on (-a,a). k(x) = 2K_0(|x|), delta(q) = k(q)/q, C = cosh X, m = n-r.

## What is proved (all d >= 1, 0 <= r <= d; |s| < a)

**Theorem 1.** |H_r(s)|^2 = 2 (d!)^2 int_R e^{2sX} J_r(X) dX and Im(H_{r+1} conj H_r) = 2 (d!)^2 int_R e^{2sX} L_r(X) dX, where

    2^n J_r = int e^{-C(sigma + sum p_i)} sigma^{m-1}/Gamma(m) prod_{i<=r} delta(p_i+mu_i) k(M - sigma),   M = sum mu_i,

over sigma, p_1..p_r, mu_1..mu_r > 0, and 2^n L_r is pi times the same integral restricted to {M < sigma}.
Hence J_r > 0, 0 < L_r <= pi J_r, so H_r has no zero on (-a,a) and **0 < omega_r <= pi** (strictly < pi if r >= 1).

*Proof.* (a) Beta integral: h(s) = d! int e^{su}(2cosh(u/2))^{-n} du, so H_r(s) = d! int (u+i pi)^r e^{s(u+i pi)}(2cosh(u/2))^{-n} du.
Multiply by the conjugate, put u = X+v, v' = X-v (Jacobian 2) and w = v + i pi. Since 4cosh(u/2)cosh(v'/2) = 2coshX - 2cosh w and
(u+i pi)(v'-i pi) = X^2-w^2,

    J_r = int_{Im w = pi} (X^2-w^2)^r (2coshX-2cosh w)^{-n} dw.

For H_{r+1} conj H_r there is an extra factor X+w. The map w -> -conj(w) shows J_r is real and
int w(...)dw = i L_r with L_r real. J_r and L_r are even in X.
(b) Let X != 0. The integrand is analytic for 0 < Im w < 2pi, so move to Im w = eps in (0,pi/2); c = cosh w then has Re c > 0.
With ell(c) = arccosh(c)^2, ell'(c) = int_R dv/(c+cosh v) = int_0^inf e^{-pc}k(p)dp, hence
X^2-w^2 = ell(C)-ell(c) = int delta(q)(e^{-qc}-e^{-qC})dq = (C-c) int int_{p,mu>0} delta(p+mu)e^{-pC-mu c} dp dmu.
Insert this r times (absolutely convergent, since int int delta(p+mu) = int k < inf).
(c) Remaining w-integral: I_m(M) = int e^{-M cosh w}(C-cosh w)^{-m}dw. For real M use a contour with Im w in (0,pi/2) if M>0 and in (pi/2,pi]
if M<0; for m >= 1 the two agree at M = 0. e^{MC}I_m has M-derivative e^{MC}I_{m-1}, tends to 0 as M -> -inf, and I_0(M) = k(M) (M != 0).
So I_m(M) = int_0^inf sigma^{m-1}/Gamma(m) e^{-sigma C} k(M-sigma) d sigma. With an extra factor w the start value is
0 for M>0 (odd integrand on R) and i pi k(M) for M<0 (line Im w = pi), which gives the restriction sigma > M and the factor pi. QED

**Theorem 2.** For r >= 1, |H_r(s)|/h(s) is strictly increasing on 0 <= s < a; equivalently rho_r >= psi(a+s)-psi(a-s).

*Proof.* Collect T = sigma + sum p_i and use int_R cosh(2sX)e^{-T cosh X}dX = 2K_{2s}(T): |H_r(s)|^2 = const int_0^inf K_{2s}(T) G_r(T)dT with
G_0 = T^{n-1}k(T)/Gamma(n). Scale every variable by T. Then G_r/G_0 is an integral, over T-independent positive weights, of
prod k(Tq_i) k(T|M-sigma|)/k(T), q_i = p_i+mu_i, sigma+sum p_i = 1. Here sum q_i + |M-sigma| >= 1.
F(z) = -z k'(z)/k(z) = zK_1/K_0 is increasing (F' = z(K_1^2-K_0^2)/K_0^2) and F(z)/z = -K_0'/K_0 is decreasing (it is the mean of cosh v under
e^{-z cosh v}dv), so F is subadditive and sum F(Tq_i)+F(T|M-sigma|) >= F(T). Thus G_r/G_0 is decreasing in T. Finally
K_{2s'}/K_{2s} is decreasing in T for s' > s >= 0, so the average of G_r/G_0 against K_{2s}G_0 increases with s. QED

**Proposition 3 (reduction).** Let d-r >= 3 be odd, lambda_1 the largest zero of Q, x_+ the largest sample in S below lambda_1 with Q > 0.
If there is no such x_+, or if some sample x in (x_+,lambda_1) satisfies

    |sin theta(x)| >= h(x_+)/h(x),      sin theta(x) := pi r! Q(x)/|H_r(x)|,  Q(x) < 0,          (P)

then (T), hence Conjecture 2.6, holds for (d,r).
*Proof.* Let t be the first grid point >= lambda_1. Beyond lambda_1 Q increases and is >= 0; Q(t-1) <= 0. For any positive sample u <= x_+,
pi r! Q(u) <= |H_r(u)| <= |H_r(x)|h(u)/h(x) <= |H_r(x)|h(x_+)/h(x) <= pi r!|Q(x)| by Theorem 2 and monotonicity of h. So a negative value dominates all
positive values before t. If x_+ does not exist one only needs a negative sample; the two largest zeros are >= 0 and, as omega_r < pi, more than 1 apart, so
a sample lies strictly between them. QED

h(x)/h(x-1) = (a+x-1)/(a-x) is explicit, so (P) concerns only the phase, i.e. omega_r near the largest zero.

## The step missing in this earlier attempt (unproved, no longer needed)

**Claim (P)** for all odd d-r >= 5 and d > 1000. It would follow from good enough upper bounds for omega_r on the
top lobe. Two stronger statements look true numerically and are unproved:
* (M1) omega_r is decreasing on [0,a). Equivalently, by Theorem 1, E_s[ Prob(M < sigma | T) ] decreases in s; it would follow from
  "Prob(M < sigma | T) increases with T", or from "L_r/J_r decreases in X > 0".
* (M2) J_{r+1}/J_r increases in X > 0 (would give rho_{r+1} >= rho_r).
(M1) says the gaps between zeros of Q grow outward. Even granted (M1), the deduction of (P) has only been sketched, not proved.
Crude bounds do not suffice as they stand: Theorem 1 alone gives only omega_r <= pi, while (P) needs omega_r to be small near lambda_1
when (d-r)/d is small, since h(x)/h(x_+) is then close to 1 per step.

## Dead ends, with the obstruction

1. **"Differentiation preserves outward-growing gaps" is false in general.** For a symmetric real-rooted p with gaps nondecreasing away from the
   centre, p' usually has the same property (no failure in 2*10^4 + 6*10^3 random trials of degree <= 17), which makes induction on r tempting. But
   p = x^m (x^2-1/16) prod_{j<M}(x^2-(5/4+j)^2) with m = 10^5, M = 10^9 violates it by about 4*10^-13 (ball arithmetic, `gap_counterexample.py`).
   The multiple zero can be perturbed to small equal gaps by continuity. So an induction needs an extra hypothesis excluding dense clusters.
2. Near such an induction: with the local gap normalised to 1, p'/p = pi cot(pi(t+alpha)) + e(t), and the step follows if E = e/pi satisfies
   E''(1+E^2) >= 2 E E'^2. This fails only when E is very large because of nearby clusters; for derivatives of the rising factorial E is unbounded at
   the edge (from distant zeros), so a case split is needed that was not carried out.
3. Term-by-term multiplier (duality) proofs of the same step fail for the outer zeros paired with their mirror images: the pair kernel is asymptotically
   linear in t, so a bound on the density of displaced zeros must be used.
4. Pointwise-in-T comparison (used for Theorem 2) does not give (M1): the configurations {M<sigma} and {M>sigma} have overlapping ranges of
   the logarithmic derivative.
5. All Taylor coefficients of omega_r at 0 beyond the first being negative would give (M1); this is false for r near d (e.g. d=6, r=3).

Making the six regimes of the earlier compactness draft effective was not attempted.

## Files and checks of the earlier attempt (those of the proof are listed in PROOF.md)

Python with numpy, scipy, python-flint.
* `python gap_counterexample.py` (rigorous, seconds). Expected: `negative: False` for m=1000, `negative: True` for m=10^5 and 10^6.
* `python check_identities.py` (floating sanity check of Theorem 1, r=1). Expected: the two members of each pair agree to 8 digits.
* `python numerical_evidence.py` (about 4 min; evidence only). Expected: smallest value of |sin theta(x)|h(x)/h(x_+) over odd gaps
  >= 5 is 1.054 at (d,r)=(10,3) for 6<=d<=60, then 1.727, 1.589, 1.631 for d=120,200,300 (all at r=d-5); zero violations of (M1)
  on a quarter-integer grid for 3<=d<=30.
(M2) and "J_r > 0, L_r/J_r decreasing" were also seen in 60-digit quadrature for d in {3,4,5,6,8,11,15,20}, X in [0,10], step 1/4 (script not kept here).
