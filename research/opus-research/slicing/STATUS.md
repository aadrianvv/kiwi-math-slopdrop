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
