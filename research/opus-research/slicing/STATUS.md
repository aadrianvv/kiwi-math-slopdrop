# Sharp slicing for origin-symmetric bodies: status

AI-generated research draft, not peer reviewed. **Verdict so far: NOT SOLVED (work in progress).**

## Exact question
For K=-K in R^n: is L_K = (det Cov K)^{1/2n}/|K|^{1/n} <= 1/sqrt(12) = L_cube?
Entropic form (Fradelizi-Marin Sola, equivalent when taken over all n): H(mu)=h(mu)-1/2 log det Cov(mu) >= (n/2) log 12
for every even log-concave probability mu on R^n.

## Literature found (December 2026)
- General (non-symmetric) sharp statement (simplex): OpenAI preprint of 5 Oct 2026, "A sharp entropy bound and the simplex
  inequality for isotropic constants" (github.com/openai/math, preprints). Klartag-Lehec (arXiv 2611.32328) say they do not assess it.
- Kipp-Milman, arXiv 2611.41211: even case H >= c n with c=1.07044 (written proof), c about 1.2282 claimed numerically;
  the conjectured value is (1/2) log 12 = 1.24245. They say explicitly that they cannot reach the sharp even constant.
- So the even sharp case is open as far as I can find.

## Line of attack
Transport T from the Gaussian to mu, J=dT, S=log J (even). For the cube S is exactly a degree-two Hermite polynomial. Try to
adapt the sharp simplex argument with chaos degree one replaced by degree two.

## Progress (route 2, promising): 1-symmetric bodies, all dimensions
Target theorem: every 1-symmetric convex body K (invariant under coordinate sign changes and permutations) in R^n has L_K <= 1/sqrt 12.
Induction on n by slicing with x_1=t. Let K_+ = K cap positive orthant, m=n-1, phi(t)=|K_t|^{1/m} (concave, nonincreasing by
Brunn-Minkowski). Permutation symmetry + induction give int t^2 phi^m = int_{K_+} x_1^2 <= (1/3) int phi^{m+2}.
So everything follows from the ONE-DIMENSIONAL LEMMA (L): for concave nonincreasing phi>=0 on [0,beta], m>=2,
   3 int t^2 phi^m * (int phi^{m+2})^m <= (int phi^m)^{m+3}.
(L) is verified numerically (max 0 at constants). Reduction: a maximiser is flat-then-affine-then-dropped (perturb phi^m linearly in a
3-dimensional family; int phi^{m+2} is strictly convex). Remaining: a two-parameter inequality for all m; G as function of the truncation
length changes monotonicity once (numerically), end value ok by a convexity argument in the flat length. n=2 is done by hand.

## Route 1 (all symmetric bodies, open): Gaussian transport functional
Local (second-variation) numerics at the cube are favourable, no global matrix argument found.

Update: plan for closing (L): put delta=1/(m+1), and compare exponent m with exponent 1 along delta in (0,1/2] at fixed y=(m+1)*log(1/phi(end)),
al=(m+1)*(flat length). The log-deficit Theta is numerically decreasing in delta with >=6% margin in the derivative inequality, and
m=1 is a polynomial identity check (done). Writing a rigorous interval verification of Theta_delta<0 (script verify_theta.py).
