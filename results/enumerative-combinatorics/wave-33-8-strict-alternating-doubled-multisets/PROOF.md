> **ID:** `Wave 33.8` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2016
> **Target / Source:** [MathOverflow 247107](https://mathoverflow.net/q/247107)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_strict_alternating_doubled.py`](checks/check_strict_alternating_doubled.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A quadratic-time recurrence and an asymptotic for strictly alternating doubled multisets

**Public enumerative question answered in full.** [MathOverflow 247107](https://mathoverflow.net/questions/247107/number-of-updown-sequences-of-1-1-2-2-cdots-n-n), asked in 2016, requests an explicit formula or recurrence for strict up-down arrangements of 1,1,2,2,...,n,n. We give a tridiagonal recurrence of quadratic arithmetic cost, its Jacobi continued fraction, and an asymptotic equivalent with leading ratio e^(−1/2). The weak-inequality variant is not the sequence under consideration.

Let a_n count the requested words, with a_0=1. Put b_(0,0)=1 and b_(0,j)=0 for j>0. All negative subscripts are zero. Then
    b_(n+1,j) = j(2j−1)b_(n,j−1) + 4j² b_(n,j)
                 + (j+1)(2j+1)b_(n,j+1),
    a_n=b_(n,0).
There are at most n+1 entries per row. The ordinary generating function is the formal J-fraction with level weights 4j² and product of up/down weights λ_j=j²(2j−1)², j≥1. Equivalently, if F_j denotes the excursion generating function from height j (never below j), then
    F_j(x) = 1 / [1−4j²x−(j+1)²(2j+1)² x² F_(j+1)(x)], and A(x)=F_0(x).
This formal equation uniquely determines all coefficients by using only bounded heights at a fixed degree.

## Largest-letter cuts and the tridiagonal operator

Weight each occurrence of letter i by x_i. Let A_i be the generating series of nonempty **odd** length words up-down with both endpoints valleys, including singleton words. Let C_i be the series of **even** length words starting with a rise (valley-to-peak, including the empty word). The alphabet is [i]. Then A_0=0, C_0=1, and
    A_i=x_i + A_(i−1)/(1−x_i A_(i−1)),   C_i=C_(i−1)/(1−x_i A_(i−1)).
Any largest letter in a non-singleton word is a peak; cut the word at all occurrences of i. Before each such peak is a nonempty odd valley-to-valley segment on [i−1]. In the odd case a final such segment remains; the only additionally allowed case is a singleton i. In the even case the suffix is an even valley-to-peak word, possibly empty. Reattaching the maximal letter automatically makes all boundary inequalities strict. These descriptions give the two identities, including the cases with no i.

Extract x_n²,x_(n−1)²,... successively from C_n. If the current factor is C_i f(A_i), then extracting x_i² gives C_(i−1)(L f)(A_(i−1)), with
    (L f)(z) = z² f(z) + (z+2z³) f'(z) + (1+z²)² f''(z)/2.
Indeed [x²] f(x+z/(1−xz))/(1−xz) is obtained from the expansion x+z/(1−xz)=z+(1+z²)x+z³x²+O(x³). Therefore a_n=(L^n 1)(0). Applying L to z^(2j) gives the coefficients j(2j−1), 4j² and (j+1)(2j+1) at heights j−1,j,j+1 respectively. This proves the recurrence. The J-fraction follows by the first-return decomposition of a Motzkin excursion from each height: a level step or one up-step, an excursion at the next height, and one down-step can be followed by an arbitrary excursion.

## Leading asymptotic: e^(−1/2) times the lifted Euler benchmark

Let E_(2n) be the secant Euler number, so that sec t=Σ E_(2n)t^(2n)/(2n)!. Then
    a_n = 2^(−n) E_(2n) [e^(−1/2)+O(1/n)].
In particular, the probability of strictness when one collapses consecutive ranks in a uniform alternating permutation tends to e^(−1/2): every strict word has 2^n distinct fully alternating lifts, by independently labeling its two occurrences.

For the proof put z=tan t and write D=d/dt. Then the operator becomes
    L = (1/2)D² + (tan t−sin t cos t) D + tan²t
in the t variable. Let u(t)=sec t exp(−sin²t/2). Direct differentiation gives
    L = u^(−1) [(1/2)D²+V(t)] u,    V(t)=−(1/2) sin²t cos²t.
Since u(0)=1, a_n is $`[(D^2/2+V)^n u](0)`$. Write ρ=π/2. The term using only derivatives is 2^(−n) u^(2n)(0). The poles at ±ρ are exactly those of e^(−1/2)sec t with identical residues, so u−e^(−1/2)sec t is analytic in |t|<3ρ. For any fixed ρ<R<3ρ its contribution to that derivative is O((2n)!R^(−2n)), exponentially smaller than E_(2n). The two nearest simple poles also give E_(2n)~2(2n)!ρ^(−2n−1).

It remains to bound all terms containing V. Coefficientwise in absolute value, u is bounded by C F(t), where F(t)=1/(1−t/ρ); subtract its nearest simple-pole parts, and bound the analytic remainder by Cauchy's estimate at a larger radius. Let V_abs be the power series with the absolute values of the coefficients of V. Since V is entire, B=V_abs(ρ)<∞. For every integer d≥0, coefficientwise,
    V_abs D^d F ≤ B D^d F.
Indeed for j≥l≥0 the ratio of coefficient j−l to coefficient j in D^d F is
    ρ^l binom(j−l+d,d)/binom(j+d,d) ≤ ρ^l.
This bounds every ordered operator word containing r multiplications by V by
    C B^r 2^(−(n−r)) (2n−2r)! ρ^(−2n+2r)
at t=0. Multiplication costs B in this scale; differentiation only increases d. Divide the sum of these bounds for r≥1 by 2^(−n)(2n)!ρ^(−2n). For r≤n/2 use binom(n,r)≤n^r/r! and (2n−2r)!/(2n)!≤n^(−2r), giving O(1/n) after summation. For r>n/2 use (2n−2r)!≤n! and bound the binomial sum by (1+2Bρ²)^n, which is negligible after multiplication by n!/(2n)!. The dominant term therefore has the stated asymptotic and error.

## Prior and scope

The initial terms and extensive numeric counts are due to Rubey/Alekseyev and logged in OEIS A275801. Known formulas for the one-sided weak condition (A005799) or two-sided weak condition (A275829) do not count the strict words. [Left to Solve's MathOverflow 247107 record](https://lefttosolve.com/p/mo-247107) explicitly marks the earlier Lean program as a restatement via remaining-multiplicity enumeration rather than a new formula. The tridiagonal recurrence uses only O(n²) arithmetic operations and O(n) stored entries, independent of enumerating multiplicity vectors. Exact target, OEIS, matching coefficient, and agent/GitHub searches located no prior equivalent recurrence or asymptotic. The earlier finite counts and basic enumeration are not claimed as new.
