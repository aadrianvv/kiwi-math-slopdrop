> **ID:** `Wave 50.8` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2017
> **Target / Source:** [arXiv:1710.05103](https://arxiv.org/abs/1710.05103)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Elizalde–Troyka (arXiv 2017; JCTA 2019) cover almost all descent sets; retained scope is the sharp uniform cycle-fraction error. Clarified that the exterior-square standard character is +1 for every cycle length d > 2 here.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed; the complete ranked statement is Lean-verified.
> **Lean 4:** [`wave50_8_ranked_closure`](../../../formalization/KiwiLean/Wave50_8Closure.lean) packages the actual permutation/cycle `Nat.card` counts, uniform limit, sharp eventual lower and `1/n + O(1/n²)` upper bounds, and exact value `1/(n−1)` at every sufficiently large odd `n`. The [strict 31-module cold replay](../../../formalization/replays/check-wave50-8-cold.sh) passed with 88 allowed-axiom reports; see the [exact scope](../../../formalization/WAVE50-8-SCOPE.md).
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-50-8.md)

---

# Uniform cycle asymptotics over all nontrivial descent sets

**Theorem.** [Elizalde–Troyka, Conjecture 5.1](https://arxiv.org/abs/1710.05103) holds. Let β_n(I) count permutations with descent set exactly I and β_n^cyc(I) count the n-cycles among them. For all sufficiently large n,

```math
\frac1{n-1}\le \max_{\varnothing\ne I\subsetneq[n-1]}
\left|\frac{n\beta_n^\mathrm{cyc}(I)}{\beta_n(I)}-1\right|
\le \frac1n+O(n^{-2}).
```

For every sufficiently large odd n, the maximum is exactly 1/(n−1).

## Statement and notation

For $`\pi\in S_n`$ the descent set is $`\mathrm{Des}(\pi)=\{i\in[n-1]:\pi(i)>\pi(i+1)\}`$; $`\beta_n(I)=\#\{\pi\in S_n:\mathrm{Des}(\pi)=I\}`$ and $`\beta_n^{\mathrm{cyc}}(I)`$ counts those $`\pi`$ that are $`n`$-cycles; $`\alpha_n(J)=\#\{\pi:\mathrm{Des}(\pi)\subseteq J\}`$ is the multinomial coefficient of the composition of $`n`$ cut at $`J`$. Since $`\beta_n(I)\ge1`$ for every $`I`$, all ratios are defined. **Conjecture 5.1** of Elizalde–Troyka (J. Combin. Theory Ser. A 165 (2019) 360–391, arXiv:1710.05103v3, §5.1) states

```math
\lim_{n\to\infty}\ \max_{\varnothing\ne I\subsetneq[n-1]}\left|\frac{n\beta_n^{\mathrm{cyc}}(I)}{\beta_n(I)}-1\right|=0 .
```

The theorem proves this with the rate displayed above. The lower bound $`1/(n-1)`$ holds for every $`n\ge3`$ (it is attained by $`I=\{1\}`$, see below); the upper bound and the odd-$`n`$ equality are asymptotic, with an ineffective threshold coming from the divisor bound. $`\mu`$ is the Möbius function, $`g_d`$ ($`d\mid n`$) a permutation of cycle type $`d^{n/d}`$, $`s_d=\mathrm{sgn}(g_d)`$, $`f^\lambda=\chi^\lambda(1)`$, and $`\tau(n)`$ the number of divisors of $`n`$.

## The ribbon character identity

For J⊆[n−1], let α(J) be the composition of n with cuts J. The ribbon with row-length composition α(I) has skew character χ_I. Its ribbon Schur function is the sum over J⊆I of (−1)^{|I|−|J|} h_{α(J)}, by the ribbon determinant, where h_α is the product of complete homogeneous functions indexed by its parts. Thus χ_I is the same alternating sum of Young permutation characters for ordered set partitions of those sizes. Its value at the identity is β_n(I) by inclusion–exclusion (permutations increasing within the α(J) blocks).

Fix d|n and let g_d have cycle type d^{n/d}. An ordered set partition fixed by g_d is a union of whole cycles in every block. Consequently its character vanishes unless J⊆dZ, in which case the value is the multinomial coefficient for α(J)/d. Writing I/d={i/d : i∈I and d|i}, the same inclusion–exclusion now gives

```math
\chi_I(g_d)=(-1)^{|I|-|I/d|}\beta_{n/d}(I/d).
```

By Elizalde–Troyka Theorem 3.1(c), $`n\beta_n^{\mathrm{cyc}}(I)=\sum_{d\mid n}\mu(d)(-1)^{|I|-|I/d|}\beta_{n/d}(I/d)`$; the $`d=1`$ term is $`\beta_n(I)=\chi_I(1)`$, so the signed error nβ_n^cyc(I)−β_n(I) is exactly $`\sum_{1<d\mid n}\mu(d)\chi_I(g_d)`$. (Elizalde–Troyka derive Theorem 3.1 from Gessel–Reutenauer's expression of cycle-type/descent-set counts through Lie characters; only the displayed identity is used here.)

By Littlewood–Richardson positivity χ_I has nonnegative irreducible multiplicities (the multiplicity of $`\chi^\lambda`$ is the number of standard Young tableaux of shape $`\lambda`$ with descent set $`I`$). The one-row and one-column characters are absent for nontrivial I: the trivial character occurs once in each Young permutation character and cancels, and the sign character only occurs in the Young permutation character for cut set [n−1]. Hence dividing the linear functional $`\mathcal E(\chi)=\sum_{1<d\mid n}\mu(d)\chi(g_d)`$ by χ_I(1) expresses the signed relative error as a convex average of the corresponding normalized irreducible errors. It remains to bound their maximum absolute value.

## Irreducible estimates

Write f=χ^λ(1). The theorem of [Fomin–Lulov](https://www.mathnet.ru/eng/znsl4388) (Zap. Nauchn. Sem. POMI 223 (1995) 219–226; J. Math. Sci. 87 (1997) 4118–4123) bounds the number $`f^\lambda_d`$ of rim-hook tableaux of shape $`\lambda`$ all of whose rim hooks have size $`d`$: $`f^\lambda_d\le m!\,d^m(n!)^{-1/d}f^{1/d}`$ with $`m=n/d`$. By the Murnaghan–Nakayama rule $`\chi^\lambda(g_d)`$ is a signed sum over exactly these tableaux, so $`|\chi^\lambda(g_d)|\le f^\lambda_d`$, and

```math
\frac{|\chi^\lambda(g_d)|}{f}
\le \frac{m!d^m}{(n!)^{1/d}}f^{-(1-1/d)}
\le C\sqrt m\, n^{-1/(2d)} f^{-(1-1/d)},
```

where the second bound follows from the uniform two-sided Stirling inequalities $`\sqrt{2\pi k}(k/e)^k\le k!\le e\sqrt k(k/e)^k`$ (using $`d^m m^m=n^m=(n^{n/d})`$); one may take $`C=e`$. Already f≥n−1 for all nontrivial nonsign irreducibles and n≥5, so this gives O(n^{-1/4}) per divisor, enough for the conjecture by the standard divisor bound τ(n)=O_ε(n^ε).

For the sharp rate, Rasala’s low-degree classification ([R. Rasala, J. Algebra 45 (1977) 132–181](https://doi.org/10.1016/0021-8693(77)90366-0), Result 3; restated with the partitions attaining each degree as [Tong-Viet, arXiv:1103.3939, Lemma 2.1](https://arxiv.org/abs/1103.3939); the [ANT 2015 exposition](https://msp.org/ant/2015/9-3/ant-v9-n3-p04-s.pdf), Lemma 3.1, lists the degree values only) shows that the only irreducibles of degree o(n³) are the four rows $`(n),(n-1,1),(n-2,2),(n-2,1,1)`$ and their transposes. More precisely, for $`n\ge15`$ the three smallest nontrivial degrees $`n-1<n(n-3)/2<(n-1)(n-2)/2`$ are attained exactly by $`(n-1,1),(n-2,2),(n-2,1,1)`$ and their transposes, and the fourth smallest is $`n(n-1)(n-5)/6`$; so off this list $`f\ge n(n-1)(n-5)/6\ge c n^3`$ for a fixed $`c>0`$. The displayed character bound then gives $`O(n^{-5/2+5/(2d)})`$, hence $`O(n^{-5/4})`$ uniformly in d. Taking ε=1/8 in the divisor bound yields $`|\mathcal E(\chi)|/f=O(n^{-9/8})`$ off the list. In particular these characters do not maximize for sufficiently large n.

For the three nontrivial low-degree rows and their transposes, set $`s_d=\mathrm{sgn}(g_d)`$. The original irreducible uses weight 1 at each g_d, and its transpose uses weight $`s_d`$.
- $`(n-1,1)`$ is the standard character; it has value −1 at each $`g_d`$, d>1, and degree n−1. For n>2 both $`\sum_{d\mid n}\mu(d)`$ and $`\sum_{d\mid n}\mu(d)s_d`$ vanish. In the signed sum, $`s_d=1`$ on the support of μ unless $`n=2M`$ with M odd, in which case the signed sum is $`2\sum_{e\mid M}\mu(e)=0`$, since M>1. Thus the normalized absolute error is 1/(n−1) for both characters.
- $`(n-2,2)`$ is the permutation character on unordered pairs minus the trivial and standard characters. On $`g_d`$, d>1, its value is $`n/2`$ if d=2, and zero otherwise. The normalized absolute error at even n is $`1/(n-3)`$, and is zero at odd n, for both transposes.
- $`(n-2,1,1)`$ is the second exterior power of the standard representation. The identity $`\chi_{\wedge^2 V}(g)=(\chi_V(g)^2-\chi_V(g^2))/2`$ gives $`+1`$ for every cycle length $`d>2`$ here (not only $`d=3`$: both $`g`$ and $`g^2`$ have no fixed points, so $`\chi_V(g)=\chi_V(g^2)=-1`$), and $`1-n/2`$ for d=2. Its degree is $`(n-1)(n-2)/2`$. The same vanishing sums as above show that for even n its absolute error before dividing by the degree is at most $`n/2+1`$, and for odd n exactly 1, for both transposes.

Explicitly, the on-list normalized errors are $`1/(n-1)`$ (standard), $`1/(n-3)`$ or $`0`$ (even/odd $`n`$, for $`(n-2,2)`$), and for $`(n-2,1,1)`$: $`2/((n-1)(n-2))`$ at odd $`n`$, $`(n-2)/((n-1)(n-2))=1/(n-1)`$ or $`(n+2)/((n-1)(n-2))`$ at even $`n`$ (the latter for the transpose when $`n/2`$ is odd, since then $`s_2=-1`$). Each is $`\le 1/n+5/n^2+O(n^{-3})`$, and the off-list errors are $`O(n^{-9/8})=o(1/n)`$.

The resulting upper bound is $`1/n+O(n^{-2})`$ for all large n; for all large odd n the standard character gives the maximal possible irreducible ratio $`1/(n-1)`$. The ribbon for I={1} has exactly the standard character (points minus the trivial character). It therefore attains the claimed lower bound at every n≥3. This also proves the exact odd-n assertion.

## Prior work and what is new

The exact Möbius formula, including its signs (Theorem 3.1(c)), the bound $`|n\beta_n^{\mathrm{cyc}}(I)-\beta_n(I)|\le (n/2)\lfloor n/2\rfloor!`$ (Lemma 5.3), the analogous uniform statement for $`\alpha_n`$ (Theorem 5.2) and the periodic and other special cases of Conjecture 5.1 (§5.2) are Elizalde–Troyka's (J. Combin. Theory Ser. A 165 (2019) 360–391); their Theorem 3.1 rests on Gessel–Reutenauer (J. Combin. Theory Ser. A 64 (1993)). The ribbon Schur function expansion and the Schur positivity of ribbons are classical (e.g. Stanley, *Enumerative Combinatorics* Vol. 2, Ch. 7; the SYT-with-descent-set multiplicity is Gessel's 1984 theorem). The character estimates are Fomin–Lulov (1995) and Rasala (1977, Result 3). What is combined here is the positive ribbon-character interpretation of every signed divisor correction, which turns the conjecture into a bound on normalized irreducible character sums and yields the missing uniform worst-case limit and its sharp order with leading constant one. Literature queries by title, exact conjecture number and the two character-bound approaches, public agent repository searches, and the earlier wave ledger did not reveal the same proof or answer in the initial check; the verification campaign repeated the search in December 2026 (arXiv search, Semantic Scholar list of the 16 works citing arXiv:1710.05103, web search) and found no later proof or disproof of Conjecture 5.1. No claim is made about an exact maximizer for general even n.

## Reproducibility

The proof is purely mathematical; no computation is used (`computation_role: SANITY-ONLY`). The campaign added [`checks/sanity_cycle_descent.py`](checks/sanity_cycle_descent.py) (standard library), which brute-forces $`\beta_n(I),\beta_n^{\mathrm{cyc}}(I)`$ for $`n\le9`$ and checks the ribbon-character identity, and for $`n\le40`$ computes every irreducible normalized error by Murnaghan–Nakayama, asserting the Fomin–Lulov inequality and Rasala's cubic degree bound. It shows that small even $`n`$ behave differently (e.g. the maximum is $`2/5`$ at $`n=6`$) and that from $`n=15`$ to $`40`$ all off-list errors are below $`1/(n-1)`$, so the odd-$`n`$ equality holds for every odd $`15\le n\le39`$ (and also for $`n=3,5,7,9,11,13`$ by brute force or the same table). Commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).
