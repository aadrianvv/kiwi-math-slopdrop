# Tsuchiya's Conjecture 2.6 (sharp lower bounds for Ehrhart coefficients)

*AI-generated research draft. Not peer reviewed.*

**Source question.** A. Tsuchiya, *Best possible lower bounds on the coefficients of Ehrhart polynomials*,
https://arxiv.org/abs/1501.02138, Conjecture 2.6: for a lattice polytope P in R^d, d >= 3, and r = 1,...,d-2,

    g_r(P) >= (1/d!) ( (-1)^{d-r} stirl(d+1,r+1) + (d! vol(P) - 1) N_{r,d} ),   best possible for every volume,

where N_{r,d} = min{ C_{r,i} : ceil((d-1)/2) <= i <= d-2 } and C_{r,i} = [z^r] (z+i)(z+i-1)...(z+i-d+1).

**Verdict: SOLVED (affirmatively), computer-assisted.** An independent AI referee rederived every step, rechecked condition (T) exactly with separate code and the scalar bounds in a different interval library, and found no gap ([report](../tsuchiya-review/REPORT.md)). No human expert has reviewed it. The computer part is an exact integer check for d <= 200 and a ball-arithmetic check of
explicit scalar inequalities in finitely many cases (Section 6).

**What is used from Tsuchiya's paper.** The conjecture holds if d-r is even (Theorem 1.5, Corollary 2.5). If d-r is odd it follows from

> (T) there is t, ceil((d-1)/2)+1 <= t <= d-1, with C_{r,i} >= C_{r,i-1} for t <= i <= d-1 and
> N_{r,d} = min_{i<t} C_{r,i} = min_{i<t} ( -|C_{r,i}| )   (i >= ceil((d-1)/2) throughout),

by Proposition 2.7, whose proof was rechecked. His computer check for d <= 1000 is not used.
Proposition 2.7 itself rests on Hibi's inequality and Higashitani's existence theorem, as in Tsuchiya's paper. Tsuchiya already reports a computer verification of the
conjecture for d <= 1000, so the new content here is d > 1000 (and a proof for d > 200 that does not depend on that computation).

**Theorem.** Let d > 200, 1 <= r <= d-5, d-r odd. Then (T) holds. For 3 <= d <= 200 and every r in 1..d-2 with d-r odd, (T) holds by exact computation.
For d > 200 the only remaining odd gap is r = d-3, which is Tsuchiya's Theorem 2.1. So Conjecture 2.6 holds for all d >= 3, 1 <= r <= d-2.

**Not claimed.** Nothing about equality cases, or about lattice polytopes with further restrictions.

## 0. Notation

k = d-r (odd, >= 5), rho = r/d, eps = k/d = 1-rho, a = (d+1)/2, h(s) = Gamma(a+s)Gamma(a-s) on (-a,a). h is even, log h is strictly convex
((log h)'' = psi'(a+s)+psi'(a-s)), so h increases on [0,a), and h(s+1)/h(s) = (a+s)/(a-s-1).

A(s) = prod_{|j|<=(d-1)/2, step 1} (s-j), Q = A^{(r)}/r!. Then C_{r,i} = Q(i-(d-1)/2). *Samples* are the points s = i-(d-1)/2, i >= ceil((d-1)/2),
i.e. s >= 0, s = (d-1)/2 mod 1, s <= a-1. Q has degree k, positive leading coefficient, k real simple zeros (by Rolle, as A has d real simple zeros), symmetric about 0. As k is odd the zeros in
[0,inf) are lambda_1 > lambda_2 > ... > lambda_q > lambda_{q+1} = 0, q = (k-1)/2 >= 2. Lobe j is (lambda_{j+1},lambda_j), m_j = max|Q| on it. By Rolle
lambda_1 < (d-1)/2 = a-1. On each lobe log|Q| is strictly concave, since (log|Q|)'' = -sum 1/(s-lambda)^2 over all zeros.

## 1. The phase representation

By the reflection formula A(s) = (1/pi) sin(pi(s-(d-1)/2)) h(s). With H_r(s) = (d/ds)^r[e^{i pi s}h(s)],
Q(s) = (1/(pi r!)) Im( e^{-i pi(d-1)/2} H_r(s) ).

**Theorem 1.** For 1 <= r <= d and |s| < a, H_r(s) != 0 and omega_r := Im(H_{r+1}/H_r) lies in (0,pi).

**Theorem 2.** For r >= 1, |H_r(s)|/h(s) is increasing on [0,a).

Let k0(x) = 2K_0(|x|), delta(p) = k0(p)/p, C = cosh X, n = d+1, m = n-r >= 1.

*Proof of Theorem 1.* The beta integral gives h(s) = d! int_R e^{su}(2cosh(u/2))^{-n}du, so H_r(s) = d! int (u+i pi)^r e^{s(u+i pi)}(2cosh(u/2))^{-n}du.
Multiply by the conjugate (variable v'), put u = X+v, v' = X-v (Jacobian 2), w = v+i pi. Since 4cosh(u/2)cosh(v'/2) = 2cosh X-2cosh w and
(u+i pi)(v'-i pi) = X^2-w^2, |H_r|^2 = 2(d!)^2 int e^{2sX}J_r(X)dX with J_r = int_{Im w=pi}(X^2-w^2)^r(2C-2cosh w)^{-n}dw. For H_{r+1}conj(H_r) there is an
extra factor X+w. The substitution w -> -conj(w) shows that J_r is real and that int w(...)dw = iL_r with L_r real. So
Im(H_{r+1}conj H_r) = 2(d!)^2 int e^{2sX}L_r(X)dX.

Let X != 0. The integrand is analytic in 0 < Im w < 2pi, so move the line to Im w = e in (0,pi/2); there c = cosh w has Re c > 0. For ell(c) = arccosh(c)^2,
ell'(c) = int_R dv/(c+cosh v) = int_0^inf e^{-pc}k0(p)dp, hence
X^2-w^2 = ell(C)-ell(c) = int_0^inf delta(p)(e^{-pc}-e^{-pC})dp = (C-c) int int_{p,mu>0} delta(p+mu)e^{-pC-mu c}dp dmu. Insert this r times (absolutely
convergent, as int int delta(p+mu) = int k0 < inf). What remains is I_m(M) = int e^{-M cosh w}(C-cosh w)^{-m}dw with M = sum mu_i. Define I_m(M) for all
real M, with Im w in (0,pi/2) for M > 0 and in (pi/2,pi] for M < 0; for m >= 1 both agree at M = 0. Then e^{MC}I_m has M-derivative e^{MC}I_{m-1} and tends to 0 as
M -> -inf, and I_0 = k0. So I_m(M) = int_0^inf sigma^{m-1}/Gamma(m) e^{-sigma C}k0(M-sigma)dsigma. With the extra factor w the start is 0 for M > 0 (odd
integrand on R) and i pi k0(M) for M < 0 (line Im w = pi). Hence

    2^n J_r = int e^{-C(sigma+sum p_i)} sigma^{m-1}/Gamma(m) prod_{i<=r} delta(p_i+mu_i) k0(M-sigma)   over sigma, p_i, mu_i > 0,

and 2^n L_r is pi times the same integral restricted to {M < sigma}. So 0 < L_r < pi J_r for r >= 1. QED

*Proof of Theorem 2.* Put T = sigma+sum p_i and use int_R e^{2sX}e^{-T cosh X}dX = 2K_{2s}(T): |H_r(s)|^2 = const int_0^inf K_{2s}(T)G_r(T)dT, with
G_0 = T^{n-1}k0(T)/Gamma(n). Scaling all variables by T, G_r/G_0 is an integral over T-independent positive weights of prod k0(Tq_i) k0(T|M-sigma|)/k0(T),
q_i = p_i+mu_i, where now sigma+sum p_i = 1, so sum q_i+|M-sigma| >= 1. F(z) = -zK_0'(z)/K_0(z) = zK_1/K_0 is increasing (F' = z(K_1^2-K_0^2)/K_0^2) and
F(z)/z is decreasing (it is the mean of cosh v under e^{-z cosh v}dv), so F is subadditive and sum F(Tq_i)+F(T|M-sigma|) >= F(T). Thus G_r/G_0 decreases in T.
For s' > s >= 0, K_{2s'}/K_{2s} decreases in T, so the average of G_r/G_0 against K_{2s}G_0, which is a constant times |H_r(s)|^2/h(s)^2, increases with s. QED

**Consequences.** Let E = |H_r|/(pi r!). There is a smooth theta on (-a,a) with 0 < theta' < pi and Q = E sin theta up to a global sign. Zeros of Q are the points
theta in pi Z; consecutive zeros differ by exactly pi in theta, so

(1.1) consecutive zeros of Q are more than 1 apart; in particular lambda_2 > q-1 = (k-3)/2.

E/h and E increase on [0,a). Lobe j contains a point tau_j with |sin theta(tau_j)| = 1, so |Q(s)| <= E(s) <= E(tau_j) <= m_j for 0 <= s <= tau_j. Hence

(1.2) |Q| <= m_2 on [0,lambda_2].

## 2. The unit-step identity

Since (s+1-a)A(s+1) = (s+a)A(s), differentiating r times and dividing by r! gives, for all real s,

(2.1) (a+s)Q(s) + (a-s-1)Q(s+1) = r int_s^{s+1} Q(v)dv.

The two weights add up to d.

## 3. Chord lemma: a good sample in the top lobe

Let phi(x) = x/(e^x-1), decreasing from 1 to 0 on (0,inf); let x_rho solve phi(x_rho) = rho, and y_rho = e^{-x_rho}. Let M = max|Q| over the samples in lobe 1.

**Lemma 3.** M >= y_rho m_1.

*Proof.* Change the sign so that Q > 0 on lobe 1, and let mu be its maximum point there. By (1.1), D(s) = Q(s+1)-Q(s) is > 0 at lambda_2 and < 0 at
lambda_1-1 > lambda_2, so there is s* in (lambda_2,lambda_1-1) with Q(s*) = Q(s*+1) =: y m_1, 0 < y < 1, and s* < mu < s*+1. By (2.1),
d y m_1 = r int_{s*}^{s*+1}Q. By log-concavity Q lies above the geometric interpolation from y m_1 to m_1 on [s*,mu] and on [mu,s*+1], so the integral is at least
m_1(1-y)/ln(1/y). With y = e^{-x}: y ln(1/y)/(1-y) = phi(x) >= rho, so x <= x_rho and y >= y_rho.
Let s_0 be the point of the sample class (s = (d-1)/2 mod 1) in (mu-1,mu]. As 1 < lambda_2 < mu < a-1, both s_0 and s_0+1 are samples. If s_0 >= s*, then s_0 in [s*,mu], where Q increases, so
Q(s_0) >= y m_1. If s_0 < s*, then s_0+1 in (mu,s*+1), where Q decreases, so Q(s_0+1) >= y m_1. In both cases the point is in lobe 1. QED

(lambda_2 > 1 because q >= 2 and lambda_2 > lambda_3 + 1 >= 1.)

## 4. Gain from lobe 2 to lobe 1

Let L = ln( (d/2+lambda_2)/(d/2-lambda_2) ), and

    G(L) = min_{0<g<=pi/2} e^{L(1/2+g/pi)}/sin g = sqrt(1+L^2/pi^2) exp( L/2 + (L/pi) arctan(pi/L) )     (minimum at tan g = pi/L).

G is increasing in L.

**Lemma 4.** m_1 >= G(L) m_2.

*Proof.* Let mu_2 be the maximum point of |Q| in lobe 2, g = theta(lambda_2)-theta(mu_2) in (0,pi). So m_2 = E(mu_2) sin g and mu_2 < lambda_2-g/pi. Let tau_1 be the
point with theta(tau_1) = theta(lambda_2)+pi/2; tau_1 > lambda_2+1/2. By Theorem 2, m_1 >= E(tau_1) >= E(mu_2)h(tau_1)/h(mu_2), so
m_1/m_2 >= h(lambda_2+1/2)/( h(lambda_2-g/pi) sin g ), as 0 <= mu_2 < lambda_2-g/pi. Now h(lambda_2+1/2)/h(lambda_2-1/2) = (a+lambda_2-1/2)/(a-lambda_2-1/2) = e^L.
If g <= pi/2, convexity of log h (chord slopes increase when the left end moves right) gives h(lambda_2+1/2)/h(lambda_2-g/pi) >= e^{L(1/2+g/pi)}.
If g > pi/2, the quotient is >= e^L, the value at g = pi/2 of the function minimised in G. QED

## 5. Sufficient conditions

Let P be the maximum of |Q| over the samples in lobes 2, 4, 6, ... (where Q has the sign opposite to lobe 1), P = 0 if there are none.

**Lemma 5.** If M >= P, then (T) holds.
*Proof.* Q > 0 and Q' > 0 on (lambda_1,inf), Q < 0 on lobe 1. Let t be the index of the first sample >= lambda_1; it exists and t <= d-1 as lambda_1 < a-1, and the
previous sample is in lobe 1 because lobes are longer than 1. So C_{r,i} >= C_{r,i-1} for i >= t, and N_{r,d} = min_{i<t}C_{r,i} because C_{r,i} >= 0 for i >= t. Positive values
before t occur only in lobes 2,4,..., so they are <= P <= M <= -min_{i<t}C_{r,i}. QED

**Proposition 6.** M >= P holds if either

(A) x_rho <= ln G(L), or

(B) with w = (1-e^{-x_rho})/x_rho  (so y_rho = rho w, because x e^{-x}/(1-e^{-x}) = rho at x = x_rho):
 (B1) w G(L)(2lambda_2-1)/d >= 1,  (B2) w G(L) >= 2,  (B3) rho w e^L (d/2+lambda_2-1)/(d/2-lambda_2+1) >= 1.

*Proof.* (A) M >= y_rho m_1 >= y_rho G(L)m_2 >= m_2 >= P by (1.2).
(B) Normalise Q > 0 on lobe 1. Let u > 0 be a sample in lobe 2, 4, ..., p = |Q(u)|. Recall M >= rho w G(L)m_2.
* u in lobe 2, u+1 <= lambda_2. All terms of (2.1) at s = u have one sign, so (a+u)p <= r m_2 and p <= 2 rho m_2 <= M by (B2).
* u in lobe 2, u+1 > lambda_2. Then u+1 is a sample in lobe 1 and (2.1) gives (a+u)p = (a-u-1)Q(u+1) - r int_u^{u+1}Q <= (a-u-1)M + r m_2. This is <= (a+u)M if
  (2u+1)M >= r m_2, which holds by (B1), as 2u+1 > 2lambda_2-1.
* u in lobe j >= 4. Then u < lambda_4 < lambda_2-2, so p <= E(u) and m_1 >= E(tau_1) >= E(u)h(lambda_2+1/2)/h(lambda_2-3/2) = E(u) e^L (d/2+lambda_2-1)/(d/2-lambda_2+1); so p <= y_rho m_1 <= M
  by (B3). QED

(A), (B1), (B2), (B3) are preserved when lambda_2 increases. So it is enough to check them with a lower bound for lambda_2.

## 6. Lower bounds for lambda_2 and verification for all d

**Power sums.** From sum j^2 = d(d^2-1)/12, sum j^4 = d(d^2-1)(3d^2-7)/240 over the zeros of A, and the effect of differentiation on the coefficients of s^{d-2}, s^{d-4},
the zeros of Q satisfy

    p_2 = sum lambda^2 = k(k-1)(d+1)/12,
    p_4 = sum lambda^4 = (d+1)k(k-1)/1440 * [ 5(d+1)(4k-6) - 2(k-2)(k-3) ] <= (d+1)^2 k(k-1)(2k-3)/144.

Let N = q-1 = (k-3)/2. By (1.1), 0 < lambda_{2+j} < lambda_2-j for 1 <= j <= N-1. With lambda_1^2 <= U := min( (a-1)^2, sqrt(p_4/2) ),

(6.1) N(lambda_2-(N-1)/2)^2 + N(N^2-1)/12 = sum_{j<N}(lambda_2-j)^2 >= p_2/2 - U,

so lambda_2 >= (N-1)/2 + sqrt( (p_2/2-U)/N - (N^2-1)/12 ) whenever the radicand is >= 0 (note lambda_2 > N > (N-1)/2). Without spacing, N lambda_2^2 >= p_2/2-U.

Put sigma = lambda_2/d. Then L = 2 artanh(2 sigma) >= 4 sigma.

**(a) d >= 1000, eps <= 0.2: (A) holds.** As y coth y <= 1+y^2/3, phi(x) <= 1-x/2+x^2/12; at x = 2.155 eps this is <= 1-eps for eps <= 0.2, so x_rho <= 2.155 eps.
As arctan(pi/L) = pi/2-arctan(L/pi) >= pi/2-L/pi, ln G(L) >= L-L^2/pi^2; G increases, so L may be replaced here by any smaller positive number.
By the bound on p_4, U <= ((d+1)/12) sqrt(k(k-1)(2k-3)/2), so

    lambda_2^2 >= ((d+1)/12) k Z(k),   Z(k) = [ k-1 - sqrt(2(k-1)(2k-3)/k) ]/(k-3).

Z(5) > 0.326, Z(7) > 0.41, and with v = sqrt(k-1), Z(k) >= v(v-2)/(v^2-2), which increases in v and is > 0.38 for k >= 9 and > 0.806 for k >= 90.
So L >= c sqrt(eps) with c = 4 sqrt(Z/12), and (A) follows from c sqrt(eps)-c^2 eps/pi^2 >= 2.155 eps, i.e. sqrt(eps) <= c/(2.155+c^2/pi^2).
With Z = 0.326 (c > 0.659) this covers eps <= 0.0898. If eps >= 0.0898, then k >= 90, c > 1.036, and it covers eps <= 0.209.

**(b) d >= 1000, 0.5 <= rho <= 0.8: (A) holds. (c) d >= 1000, 0.01 <= rho <= 0.5: (B) holds.** Here 0.2 <= eps <= 0.99. From (6.1) with U <= (a-1)^2 < d^2/4,
k(k-1)/(24N) >= k/12, 4N = 2(k-3), N^2-1 <= k^2/4 and d >= 1000,

    sigma >= S(eps) := eps/4 - 1/800 + sqrt( eps/12 - eps^2/48 - 1/(2(1000 eps-3)) ),   increasing in eps.

On an interval rho in [p,p'] use S(1-p') and x_p. For (A) it suffices that phi(ln G) <= p at sigma = S(1-p'); for (B), w decreases in x and y_rho = rho w increases in rho, so it suffices to check
(B1)-(B3) with rho = p, x = x_p, sigma = S(1-p'), 1/d = 1/1000. `verify_scalar.py table` does this in ball arithmetic with 30 intervals of length 0.01 for (b) and 98 of length 0.005 for (c).

**(d) d >= 1000, rho <= 0.01: (B) holds.** By (1.1), 1/2-sigma < (r+3)/(2d) <= 2 rho, since r >= 1. So e^L >= (1-2rho)/(2rho) >= 0.49/rho >= 49, L > pi. For L >= pi,
(L/pi)arctan(pi/L) >= pi/4 and sqrt(1+L^2/pi^2) >= sqrt 2, so G >= sqrt2 e^{pi/4}e^{L/2} >= 2.16/sqrt(rho). Since 2ln(1/rho) <= 1/rho-rho, phi(2ln(1/rho)) <= rho, so x_rho <= 2ln(1/rho)
and w >= (1-rho^2)/(2ln(1/rho)). As sqrt(rho)ln(1/rho) increases on (0,e^{-2}) and is < 0.461 at 0.01, wG > 1.079/0.461 > 2.3: (B2). As (2lambda_2-1)/d >= 1-5rho >= 0.95: (B1).
Finally (d/2+lambda_2-1)/(d/2-lambda_2+1) >= (1-3rho)/(3rho) >= 0.97/(3rho), so the left side of (B3) is at least
0.9999*0.49*0.97/(6 rho ln(1/rho)) >= 0.079/0.0461 > 1.

**(e) 150 <= d <= 1000.** For each odd k >= 5 with r = d-k >= 1, `verify_scalar.py range 150 1000` certifies (A) or (B) in ball arithmetic from the larger of (6.1), with the exact p_2, p_4, and
lambda_2 > (k-3)/2. There are 242748 pairs and no failure.

**(f) 3 <= d <= 200.** `verify_small.py 200` checks (T) itself in integer arithmetic for all 9801 pairs with d-r odd, 1 <= r <= d-2.

(a)-(f) with Lemma 5 prove the Theorem. QED

## 7. Verification scripts

Python with python-flint.
* `python verify_scalar.py table` (instant). Expected: two lines ending in `True`.
* `python verify_scalar.py range 150 1000` (seconds). Expected: `pairs 242748 failures 0 []`. The method is not sufficient for small d: for `range 60 60` there are failures. That is why (f) is needed.
* `python verify_small.py 200` (seconds). Expected: `d <= 200 pairs 9801 failures []`.
* `python sanity_lemmas.py 6 7 8 12 25 40 100` compares Lemmas 3 and 4, (2.1), (6.1) and M >= P with the actual polynomials. Not part of the proof. Expected: chord, gain and M_over_P at least 1,
  lam positive, ident negligible.
* `python check_identities.py`: floating check of Theorem 1 for r = 1.

The earlier attempts and their obstructions are kept in STATUS.md.
