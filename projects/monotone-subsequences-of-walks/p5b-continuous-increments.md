# The continuous case has a different logarithmic power

> **Verification campaign (2026-12):** VERIFIED (targeted read; the proof below read in full, the occupation bound it imports from `supporting/walks/clock.md` read for coherence) — [report](../../review/reports/r010.md)

Let $L_n$ be the longest increasing subsequence length of a walk with iid increments of mean zero and finite positive variance, having a density $g$ with
$$
 \sum_{j\in\mathbb Z}\operatorname*{ess\,sup}_{[j,j+1]}g<\infty .
$$
We propose
$$
 \mathbb E L_n\le \sqrt n\,(\log n)^{3/4}(\log\log n)^{O(1)} .        \tag{1}
$$
This includes the centered Gaussian, uniform and Laplace laws studied by [Mendonça, equation (10) of v2](https://arxiv.org/abs/1610.02709) and discussed in [Mendonça, Schawe and Hartmann, equation (6)](https://arxiv.org/abs/1907.00486). In particular $L_n/(\sqrt n\log n)\to0$ in mean and probability, contradicting the proposed asymptotic. The [continuous lower construction](supporting/walks/continuous.md) gives the matching logarithmic exponent in those three examples. The simple symmetric walk instead has exponent $3/2$ for the logarithmic correction under weak order. The latter observation alone would not test a conjecture about continuous increments.

**Lean verification.** The [ranked proof](../../formalization/KiwiLean/P5b/Ranked.lean)
and [canonical iid models](../../formalization/KiwiLean/P5b/Models.lean)
verify the three laws and the strict-order refutation. Lean derives the
stronger mean order $\sqrt n(\log n)^{3/4}$ from P5a by ruling out ties;
it does not re-formalize the original fine-bin proof below. Replay with
[`check-p5b.sh`](../../formalization/replays/check-p5b.sh).

## Proof of (1)

Use the notation and scaling of the [clock proof](supporting/walks/clock.md). The density condition survives any fixed nonzero rescaling. For a fine bin $B$ of length $1/M$ in $[z,z+1)$, $z\in\mathbb Z$, one has
$$
 \mathbf P_t(S_{t+1}\in B)\le \frac C M \sum_{j\in\mathbb Z}a_j K(S_t-z-j),
 \qquad a_j=\operatorname*{ess\,sup}_{[-j-2,-j+2]}g .
$$
Indeed use $j=\lfloor S_t-z\rfloor$ and the strict lower bound on $K$ on $[0,1]$. Thus for any predictable nondecreasing fine-bin schedule with integer parts spanning less than $H$, the sum of conditional hit probabilities in $n$ trials is bounded pathwise by $CF_H/M$ since every common shift remains admissible and $\sum_j a_j<\infty$.

For a fixed starting integer and $H$ a power of two, list the $HM$ fine bins in order. Any prescribed numbers of hits in the bins define a predictable schedule. At each step aim for the first unfinished bin, advancing upon completing its prescribed count. Stop after all counts are fulfilled or at time $n$. If a subsequence realizing these bin counts exists, the greedy schedule completes them by induction on the hits. We use times $1,\ldots,n$ for the observations, which has the same subsequence law as $0,\ldots,n-1$ by translation.

For the schedule let $Z$ be the hit count and $P$ the sum of conditional hit probabilities, padding with zero after stopping. Then $\mathbb E\exp(Z-(e-1)P)\le1$ by conditioning at each step. Fix a sufficiently large integer $A$. For target total $AHM$ the number of schedules is at most $(e(A+1))^{HM}$ by stars and bars. The probability of any completion with $P\le AHM/(2(e-1))$ is at most
$$
 \exp\big(HM(1+\log(A+1)-A/2)\big).
$$
Take a union bound over polynomially many relevant starting integers and dyadic $H\ge\sqrt n$ in the range of the clock proof.

That proof gives $F_H\le C H(\log n)^{3/2}(\log\log n)^b$ for some fixed $b$ with probability $1-O(n^{-3})$ at the chosen width $H$, which includes the position at time $n$ in the range test. Take $M=\lceil(\log n)^{3/4}(\log\log n)^{b/2+1}\rceil$. Then $CF_H/M$ is below the preceding budget for large $n$. The integer parts of the whole path fit in a width $H$ interval with admissible starting point. Any increasing subsequence of length at least $AHM$ would realize one of the tested schedules via its initial $AHM$ observations. We conclude $L_n<AHM$ there. Using $\mathbb E H\ll\sqrt n$ and the bound $n$ on the exceptional event proves (1).

## Statement (added in the verification campaign)

Let $X_1,X_2,\ldots$ be iid real random variables with $\mathbb E X_1=0$ and $0<\mathbb E X_1^2<\infty$, whose law has a density $g$ with $\sum_{j\in\mathbb Z}\sup_{[j,j+1]}g<\infty$ (essential suprema). Let $S_0=0$, $S_t=X_1+\cdots+X_t$, and let $L_n$ be the length of a longest increasing subsequence of $S_0,\ldots,S_{n-1}$; since the law has a density, ties have probability zero and strict and weak increase give the same $L_n$ almost surely. Then there are $b<\infty$ and $C<\infty$, depending on the law, with
$$
 \mathbb E L_n\le C\sqrt n\,(\log n)^{3/4}(\log\log n)^{b}\qquad\text{for all large }n .
$$
Consequently $\mathbb E L_n/(\sqrt n\log n)\to0$ and $L_n/(\sqrt n\log n)\to0$ in probability. This applies to the centered uniform, Laplace and Gaussian laws, which are the three finite-variance laws of Table 2 of [Mendonça, arXiv:1610.02709v2](https://arxiv.org/abs/1610.02709), whose Eq. (10) on p. 8 conjectures $L_n\sim e^{-1}\sqrt n\ln n+\tfrac12\sqrt n$ for finite-variance steps (Eq. (11) in v1); under any reading of $\sim$ (in mean, in probability or almost surely) that conjecture fails for these laws. The matching lower bound $\mathbf P\{L_n\ge c\sqrt n(\log n/\log\log n)^{3/4}\}\ge p>0$ for these three laws is [the continuous lower construction](supporting/walks/continuous.md); the sharp order $\mathbb E L_n\asymp\sqrt n(\log n)^{3/4}$ for all spread-out laws is part of [P5a](p5a-centered-walks.md) and is credited there.

## Prior work and what is new (added in the verification campaign)

* [Angel, Balka and Peres](https://arxiv.org/abs/1407.2860) (Math. Proc. Cambridge Philos. Soc. 163 (2017) 173–185) prove $\mathbb E L_n\le n^{1/2+o(1)}$ for every centered walk of finite variance (Theorem 1); this does not decide the logarithmic correction.
* [Mendonça](https://arxiv.org/abs/1610.02709) (J. Phys. A 50 (2017) 08LT02), Eq. (10) and Table 2 of v2, conjectures $e^{-1}\sqrt n\ln n+\tfrac12\sqrt n$ from simulations with uniform, Laplace and Gaussian steps and asks for "any proof, disproof, or correction". [Mendonça, Schawe and Hartmann](https://arxiv.org/abs/1907.00486) (Phys. Rev. E 101 (2020) 032102), Eq. (6), restate it for $\mathbb E L_n$. [Mendonça (2026), arXiv:2605.29185](https://arxiv.org/abs/2605.29185), Eq. (6) and the paragraph after it, still quotes $\sqrt n\log n$ for finite-variance walks and says that for continuous increments it "remains unclear" whether the $\log n$ correction is real. These are numerical works; none contains a proof.
* The proof uses the occupation bound $F_H\lesssim H(\log n)^{3/2}(\log\log n)^{O(1)}$ of [the clock proof](supporting/walks/clock.md) (part of P5a), a standard exponential supermartingale for Bernoulli sums, a stars-and-bars count and a greedy matching argument.
* **What is new here**, as far as the searches recorded in the [review report](../../review/reports/r010.md) show: the reduction of the continuous case to the general occupation bound by fine bins of width $(\log n)^{-3/4+o(1)}$, which halves the logarithmic power to $3/4$ and disproves Mendonça's conjecture for its three test laws. No earlier proof or disproof of that conjecture was found. The sharp general theorem is credited to P5a.

## Reproducibility

The proof uses no computation and none is bundled for this part (`computation_role: NONE`).
