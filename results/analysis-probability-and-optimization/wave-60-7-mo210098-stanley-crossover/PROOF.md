> **ID:** `Wave 60.7` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2015
> **Target / Source:** [MathOverflow 210098](https://mathoverflow.net/q/210098)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/analytic-stanley-splice-replay.py`](checks/analytic-stanley-splice-replay.py)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/analytic-stanley-log-gaussian.md`](supporting/analytic-stanley-log-gaussian.md)
> **Scope & Prior-Work Credit:** Combines Wave 60.7 (square-root-scale law) + Post-Wave Audit 2.2 (logarithmic-window CLT for m -> infinity, m = O(log n), standardized by actual mean and variance). The CLT for every fixed m is prior (Abrams–Babson–Landau–Landau–Pommersheim, EJC 2026, arXiv:1204.2872); the log-window part extends it to m -> infinity. All transition regimes and full MO 210098 are NOT claimed.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-60-7.md)

---

# A crossover law for Stanley's alternating-block subsequences

**External question and exact scope.** In [MathOverflow 210098 (2015)](https://mathoverflow.net/q/210098), Richard Stanley asks what limits can arise between longest increasing and longest alternating subsequences, explicitly naming $`m=\lfloor\sqrt n\rfloor`$ and $`m=\lfloor\log n\rfloor`$. For the square-root choice we prove

```math
\frac{L_m-4\lfloor\sqrt n\rfloor-1}{n^{1/3}}
\ \Longrightarrow\ 
2^{1/3}\sqrt{(\xi_1+\xi_2+\xi_3+\xi_4)_+},
```

where the $`\xi_i`$ are independent GUE Tracy–Widom variables. It has a nonzero atom at zero and a nonzero continuous part, and hence is neither Gaussian nor Tracy–Widom. We prove the complete fixed-$`\sqrt n`$-scale family below, including all its critical values. A classification of arbitrary transition scales $`m=m_n`$ is not claimed here. The named logarithmic-run regime ($`m\to\infty`$, $`m=O(\log n)`$, standardized by actual mean and variance) is proved separately in the bundled companion Post-Wave Audit proof [`supporting/analytic-stanley-log-gaussian.md`](supporting/analytic-stanley-log-gaussian.md).

The comparisons of the subsequence are $`m`$ up, $`m`$ down, $`m`$ up, and so on, stopping at an arbitrary point. A full run refers to $`m`$ comparisons, so $`j`$ completed runs use $`jm+1`$ vertices. For a fixed $`c>0`$ and real $`\mu`$, assume

```math
m=c\sqrt n+\mu n^{1/6}+o(n^{1/6}).
```

Set $`d=c^2/4`$, $`k=\lfloor1/d\rfloor`$, $`r=1-kd`$, and

```math
Z_k=k\sqrt d\,\mu-d^{2/3}\sum_{j=1}^k\xi_j.
```

Use $`Z_0=0`$. Then:
- If $`r>0`$,

```math
\frac{L_m-(km+1+2\sqrt{rn})}{n^{1/6}}
\Longrightarrow r^{1/6}\xi_{k+1}-Z_k/\sqrt r.
```

- If $`r=0`$ (thus $`k\ge1`$),

```math
\frac{L_m-(km+1)}{n^{1/3}}\Longrightarrow 2\sqrt{(-Z_k)_+}.
```

## One run and two clocks for completing successive runs

Realize the random permutation via the relative ranks of the first $`n`$ independent uniform $`[0,1]`$ values in an infinite stream. For a single unrestricted monotone subsequence, let $`T_s`$ be the earliest time enough points have appeared to form one of length $`s`$ (either specified sign has the same law). For $`s=m+O(1)`$, at the deterministic time $`t=\lfloor dn+x n^{2/3}\rfloor`$,

```math
\Pr(T_s\le t)=\Pr(\mathrm{LIS}_t\ge s).
```

By [Baik–Deift–Johansson](https://arxiv.org/abs/math/9810105) and
$`2\sqrt t=c\sqrt n+x n^{1/6}/\sqrt d+o(n^{1/6})`$, the limiting distribution of
$`(T_s-dn)/n^{2/3}`$ is $`\sqrt d\,\mu-d^{2/3}\xi`$. This uses only single-time LIS limits, not a correlation assumption between overlapping prefixes.

A **relaxed clock** $`\underline T_j`$ is obtained by repeatedly starting afresh after the previous stop, ignoring both the shared endpoint and its value, and waiting for $`m`$ fresh points forming a monotone subsequence with the prescribed sign. Each actual full run uses at least $`m`$ new points strictly after the previous turning point. By induction, $`\underline T_j`$ is no later than the completion time of any such $`j`$ runs. Its successive increments are independent by the stopping-time property of the iid stream, and each has the single-run limit above. Thus

```math
(\underline T_j-jdn)/n^{2/3}\Longrightarrow Z_j.
```

For a **constructive clock** $`\overline T_j`$, put $`w=n^{-1/2}`$ (for large $`n`$) and use only values in $`I=[w,1-w]`$ for the main part of a run. In the first run wait for $`m`$ central points increasing, then wait for a value above $`1-w`$. In each later run, the previous endpoint is already beyond $`I`$ on the appropriate side. Wait for $`m-1`$ central points of the current sign, then for a fresh value beyond the other end of $`I`$. Each step makes exactly the prescribed number of comparisons, including the first; every peak or valley lies outside $`I`$.

The central subsequence of the iid stream is itself iid, with independent geometric gaps of mean $`1/(1-2w)`$. Its required number of entries has the law of $`T_{m+O(1)}`$, which is $`O_P(n)`$ by the single-run limit. For any fixed $`C`$, the expected additional gaps among the first $`\lfloor Cn\rfloor`$ retained values are $`O(nw)=O(\sqrt n)`$. Markov's inequality and tightness show the time overhead is $`o_P(n^{2/3})`$. The extra wait for the extreme endpoint has mean $`1/w=\sqrt n`$ and is likewise negligible. The increments are independent, each using a fresh stream after a stopping time. Therefore

```math
(\overline T_j-jdn)/n^{2/3}\Longrightarrow Z_j
```

for each fixed $`j`$. This is a usable comparison even though the actual optimal turning times need not be stopping times or independent.

## Noncritical scales

If $`r>0`$, with probability tending to one the constructive clock finishes $`k`$ runs by $`n`$ and the relaxed clock cannot finish $`k+1`$. For $`k=0`$ this just says there is no complete first run, so BDJ applies directly. For $`k\ge1`$, on this event the remaining partial run is at most the ordinary LIS/LDS length in the suffix after $`\underline T_k`$, and at least the central LIS/LDS after $`\overline T_k`$, with its length capped at $`m`$ if necessary. Both suffix lengths before taking a longest subsequence are $`rn+O_P(n^{2/3})`$. The cap does not apply with probability tending to one, since $`2\sqrt r<c`$.

A suffix after either clock is a fresh iid stream, independent of the past clock. Given its length $`R_n=rn+O_P(n^{2/3})`$, the final unrestricted LIS/LDS has centered fluctuations $`R_n^{1/6}\xi_{k+1}`$ in distribution, asymptotically independent of the clock. Formally, conditional on any $`R_n\to\infty`$, the expected value of each bounded continuous test function of the normalized LIS converges to the same constant uniformly once $`R_n`$ is large. For the central suffix, conditional on the count $`J_n`$ of central values the same assertion applies; $`J_n=R_n+O_P(\sqrt n)`$ by Markov on discarded values. Its mean term $`2\sqrt{J_n}`$ therefore differs from $`2\sqrt{R_n}`$ by $`o_P(n^{1/6})`$. Expanding $`2\sqrt{R_n}`$ around $`rn`$ shows that the upper and lower bounds have the same displayed limit. The result follows by distributional squeezing.

## Critical scales: the atom

If $`r=0`$, the normalized remaining suffix lengths after the two clocks are

```math
(n-\underline T_k)_+/n^{2/3},\quad (n-\overline T_k)_+/n^{2/3}
\Longrightarrow (-Z_k)_+ .
```

An LIS/LDS in either suffix, central-filtered for the constructive lower bound, equals twice the square root of the suffix length plus $`o_P(n^{1/3})`$ in this regime. Indeed, condition on the clock (and then on the central count if relevant). The number discarded has expectation at most $`2w n`$ and thus is $`o_P(n^{2/3})`$. For large conditional counts use the normalized LIS law of large numbers from BDJ; for bounded counts their contribution after normalization is negligible. More explicitly, on the tight range $`R_n=O_P(n^{2/3})`$, the error ratio to $`\sqrt{R_n}`$ tends to zero as the count increases, while uniformly bounded counts give errors $`O(1)`$. A completed $`k+1`$-st run is impossible with probability tending to one, since the relaxed clock for $`k+1`$ has linear-time center $`(k+1)dn>n`$.

If the constructive $`k`$-th run fails to finish, the lower bound still cannot fall below $`km+1-O_P(n^{1/6})`$. After the first $`k-1`$ constructed runs, the remaining time is $`dn+O_P(n^{2/3})`$. Fix a large constant $`M`$; with probability as close to one as wanted there is at least $`\lfloor dn-Mn^{2/3}\rfloor`$ time remaining after this stop. In this fixed-length fresh suffix the central monotone length has value $`m+O_P(n^{1/6})`$, by BDJ, the square-root time expansion and the same central count estimate. Use up to $`m`$ additional monotone points connected to the previous extreme endpoint; if $`k=1`$, start directly and use up to $`m+1`$. The loss from the $`km+1`$ baseline is $`O_P(n^{1/6})`$, which vanishes on the critical scale. Together the upper and lower bounds squeeze the limit to $`2\sqrt{(-Z_k)_+}`$.

The Tracy–Widom law is continuous with full support; so is its finite independent sum. Thus the critical limit has atom $`\Pr(Z_k\ge0)`$ strictly between zero and one and a nondegenerate continuous part on the positive half-line. At $`c=1,\mu=0`$, $`d=1/4,k=4`$, giving exactly the $`\lfloor\sqrt n\rfloor`$ formula above.

## Prior work and what is new

The endpoints of Stanley's question are classical: f(n)=1 (alternating subsequences) is Gaussian ([Stanley, Michigan Math. J. 57 (2008)](https://arxiv.org/abs/math/0511419); [Widom, arXiv:math/0511533](https://arxiv.org/abs/math/0511533)), and f(n)≥n is the Baik–Deift–Johansson Tracy–Widom law. For **every fixed** m the pattern (U^m D^m)^∞ is a fixed non-constant up/down pattern, so a CLT with linear mean and variance is [Abrams–Babson–Landau–Landau–Pommersheim, *A central limit theorem for repeating patterns*, Electron. J. Combin. 33(2) (2026) #P2.56, arXiv:1204.2872](https://doi.org/10.37236/13304), Theorem 4 and Corollary 6; their bounded-defect concatenation ("combinatorial pattern") property is the fixed-m analogue of the splice inequality (1) in the supporting file. The upper-tail large-deviation rate used there is Deuschel–Zeitouni (arXiv:math/9803035, Theorem 2), first computed by Seppäläinen.

**Novelty boundary.** The one-run LIS law is classical. Neither a multitime Airy-process theorem nor independence of true optimal run times is asserted. The contribution is the two renewal clocks, the full fixed-square-root scaling regimes, and the explicit non-Gaussian critical law. The [Left to Solve record](https://lefttosolve.com/p/mo-210098) carries a simultaneous log/square-root formal target and reports no complete proof; while this file settles the square-root scaling regimes and the bundled companion [`supporting/analytic-stanley-log-gaussian.md`](supporting/analytic-stanley-log-gaussian.md) settles the logarithmic-run window, arbitrary intermediate regimes and the full MO 210098 problem are not claimed. The underlying forum post independently asks about the square-root regime and what other distributions are possible; both of those explicit questions are answered by this result. Targeted searches and the cross-wave catalogue did not disclose a matching result.

## Reproducibility

Role: **SANITY-ONLY** — neither proof uses computation. `python3 checks/analytic-stanley-splice-replay.py [N]` (from this directory; standard library; default N=7, about 1–3 s) checks the pair-count DP against brute force for permutations of length ≤ 5 and the splice inequality (1) of the supporting file for every permutation of length ≤ N, m ≤ 4, and every cut. Expected output: `Verified 184928 exact splice inequalities.`
