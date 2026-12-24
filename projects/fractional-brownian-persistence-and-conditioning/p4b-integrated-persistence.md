# The one-sided persistence exponent of integrated fractional Brownian motion is asymmetric

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r024.md)

> **Lean:** [Full theorem](../../formalization/KiwiLean/P4b/FullIntegratedPersistence.lean) · [Replay](../../formalization/replays/check-p4b.sh). The proof includes existence of continuous fractional Brownian motion at each Hurst index and checks the rate for actual integrated paths at the weak barrier 1. It checks the Brownian midpoint directly, adapting the tilt-parameter maximizer method of [Dembo–Ding–Gao, §3](https://arxiv.org/abs/1205.5596) to integrated Brownian paths. The midpoint exponent is classical ([Sinai](https://doi.org/10.1007/BF01036528)); it is not assumed by the Lean proof.

Let $B_H$ denote standard fractional Brownian motion with Hurst index $0<H<1$, and put
$$
 I_H(t)=\int_0^t B_H(u)\,du,\qquad
 \Pr\{I_H(t)\le1,\ 0\le t\le T\}=T^{-\theta(H)+o(1)}.
$$
[Molchan and Khokhlov](https://arxiv.org/abs/math/0212281) proposed $\theta(H)=H(1-H)$. [Molchan (2025)](https://arxiv.org/abs/2509.10265v1) argued against this formula under a strict monotonicity assumption. We prove strict asymmetry directly, without that assumption, and quantify the failure of the formula near $1/2$. See the [comparison of hypotheses](supporting/fractional/integral-prior.md).

**Theorem.** For every $0<H<1/2$,
$$
                     \theta(H)>\theta(1-H).
$$
Moreover $\theta$ is locally Lipschitz on $(0,1)$ and strictly decreasing in a neighborhood of $1/2$, with $\theta(A)-\theta(B)\ge c(B-A)$ throughout some such neighborhood for $A<B$. In particular, for some $c,\eta_0>0$,
$$
       \theta(1/2-\eta)\ge \tfrac14+c\eta,\qquad
       \theta(1/2+\eta)\le \tfrac14-c\eta,\qquad 0<\eta<\eta_0.      \tag{1}
$$
In particular the proposed formula fails at **every** point of a punctured neighborhood of $1/2$. The strict paired comparison alone does not determine on which side of the proposed value either exponent lies for a general complementary pair.

[Molchan (2018), Propositions 1(a), 2(a)](https://arxiv.org/abs/1806.04949) gave the non-strict comparison of exponents and the associated covariance inequality. We obtain strictness by speeding up the process with larger covariance, repairing the comparison at long lags with a small independent perturbation. A Gaussian log-concavity estimate controls the effect on the exponent linearly in the perturbation variance.

## 1. Stationary form

We use the classical identification of $\theta(H)$ with the stationary persistence exponent for the normalized Lamperti transform
$$
          X_H(s)=\sqrt{2+2H}\,e^{-(1+H)s} I_H(e^s).
$$
See [Molchan, §2](https://arxiv.org/pdf/1806.04949#page=2) or [Aurzada and Kilian, §2, equation (8)](https://arxiv.org/abs/2007.01254). In particular
$$
 \theta(H)=\lim_{T\to\infty}-T^{-1}\log\Pr\{X_H(s)\le0,\ 0\le s\le T\}
 \in(0,\infty), \qquad \theta(1/2)=1/4 .
$$
The last value is the classical integrated Brownian exponent. Strict and weak zero barriers agree on compact stationary intervals by regression on the first value, since its coefficient is continuous and strictly positive. For the original level-one event one can first use a strict barrier $1+\epsilon$ for the upper bound and apply self-similarity. The stationary covariance, by integrating $\tfrac12(u^{2H}+v^{2H}-|u-v|^{2H})$, is
$$
 R_H(t)=\frac{(4+4H)\cosh(Ht)-2\cosh((1+H)t)+(2\sinh(t/2))^{2+2H}}{2+4H},
                 \qquad t\ge0.                                       \tag{2}
$$
It is positive since the original covariance is positive at positive times. On every compact parameter interval $J\subset(0,1)$ there are $A,\lambda>0$ such that
$$
  |R_H(t)|+|\partial_H R_H(t)|+t|R_H'(t)|\le A e^{-\lambda t},\qquad t\ge1.
                                                                     \tag{3}
$$
Indeed expand $(1-e^{-t})^{2+2H}$ in (2) to cancel the growing terms. The remaining decays have rates at least $\min(H,1-H)$ and parameter derivatives cost at most a factor $O_J(1+t)$. Also
$$
 R_H(t)=1-(1-H^2)t^2/2+o_J(t^2)
$$
uniformly at zero. The expansion can be differentiated once in $H$, or once in $t$ with remainder $o_J(t)$ in the latter case, directly from (2). In particular the derivatives of $R_H$ in $H$, and in a time dilation factor applied to its argument, divided by $t^2$ extend continuously to zero. We have $R_H(t)<1$ for $t>0$, since equality would imply periodicity and contradict (3).

## 2. A strict covariance comparison

Let $a\in(0,1/2)$ and $b=1-a$. For some $c_a>0$,
$$
                R_b(t)-R_a(t)\ge c_a\min(t^2,1)e^{-at},\qquad t\ge0. \tag{4}
$$
For the proof expand (2) as
$$
 R_H(t)=
 \frac{1+H}{1+2H}e^{-Ht}
 -\frac{1}{2+4H}e^{-(1+H)t}
 +\frac{1+H}2 e^{-(1-H)t}
 -\frac{H(1+H)}3 e^{-(2-H)t}
 +\sum_{n\ge4}\frac{(-1)^n\binom{2+2H}n}{2+4H}e^{-(n-1-H)t}.
$$
The coefficients have absolutely summable first moments by the binomial coefficient bound $O_H(n^{-3-2H})$. In $R_b-R_a$ the coefficients at rates $a,b$ are respectively
$$
       \frac{a(1-2a)}{2(1+2a)},\qquad \frac{b(1-2a)}{2(1+2b)} .
$$
All series terms from $n\ge4$ are positive after subtraction by the signs of the binomial coefficients. The only other rates are $1+a,1+b$. The signed mass and first moment both vanish by the value and derivative at zero. Hence from $e^{-xt}$ in the sum we may subtract the affine function interpolating it at $x=1+a,1+b$. For $t>0$ the difference is strictly positive outside this interval by strict convexity. The contribution at rate $a$ alone is therefore a lower bound equal to
$$
       \frac{a(1-2a)}{2(1+2a)}
        \left[e^{-at}-e^{-(1+a)t}
              -\frac{e^{-(1+a)t}-e^{-(1+b)t}}{b-a}\right].
$$
The bracket divided by $t^2 e^{-at}$ tends to $(1+b-a)/2$ at zero, and divided by $e^{-at}$ it tends to one at infinity. This proves (4).

We need the strict first variation at the midpoint. Set $D(t)=\partial_H R_H(t)|_{H=1/2}$. Dividing the preceding bound by $b-a$ and sending $a\uparrow1/2$ gives
$$
        D(t)\ge \tfrac18 e^{-t/2}\big[1-(1+t)e^{-t}\big]
             \ge c_0\min(t^2,1)e^{-t/2}                               \tag{5}
$$
for some absolute $c_0>0$.

## 3. Perturbing a Gaussian orthant probability

Fix a compact $J\subset(0,1)$ containing the relevant parameters. Throughout let $R(t)=R_H(ut)$ with $H\in J$ and $1\le u\le2$. Fix the covariance
$$
      S(t)=R_{1/2}(2\kappa t)=(3e^{-\kappa t}-e^{-3\kappa t})/2
$$
for sufficiently small $\kappa>0$. We choose $\kappa<\lambda/2$ in (3) and so small that, uniformly for the family above,
$$
                S(t)-R(t)\ge c_J\min(t^2,1)e^{-\kappa t}.             \tag{6}
$$
This holds on a common tail by (3) and $S(t)\ge e^{-\kappa t}$. On the remaining compact interval $(1-R(t))/t^2$ has a uniform positive lower bound by §1, and $1-S(t)\le C\kappa^2t^2$.

Let $p_R(T)$ be survival below zero on $[0,T]$ for a centered stationary Gaussian process of covariance $R$. For $0<\epsilon<1/2$ put $R_\epsilon=(1-\epsilon)R+\epsilon S$. There is $C_J$ independent of $T,H,u$ such that
$$
                     p_{R_\epsilon}(T)\le p_R(T)^{1-C_J\epsilon}.     \tag{7}
$$
To prove this fix a finite time grid, and denote the corresponding covariance matrices by $A,B$ for $R,S$. They are strictly positive definite on distinct times since the exponential decay gives a continuous spectral density positive on some open interval, and distinct exponentials are linearly independent there. For $X\sim N(0,A)$ let
$$
                p(x)=\Pr(X_i\le x_i\ \text{for all }i),\qquad
                \nu=\nabla\log p(0).
$$
Prékopa's theorem gives log-concavity of $p$ by integrating the Gaussian density on a translated orthant. Hence $p(x)\le p(0)e^{\nu\cdot x}$ and $\nu\ge0$ coordinatewise. Differentiating the translated density shows that $-A\nu$ is the conditional mean of $X$ on this orthant at zero. Consequently
$$
                         \nu^\top A\nu\le2\log(1/p(0)).
$$
Indeed the unconditional exponential moment of $-\nu\cdot X$ is $e^{\nu^\top A\nu/2}$ and is at least $p(0)e^{\nu^\top A\nu}$ by conditional Jensen.

For these nonnegative weights we have $\nu^\top B\nu\le C\nu^\top A\nu$ uniformly on all grids. Group times into half-open unit intervals and let $w_k$ be the sum of weights in each. The $A$ form is at least $c\sum w_k^2$ by positivity and the uniform positive minimum of $R$ on $[0,1]$. The $B$ form is at most $C\sum_{k,l} e^{-\kappa|k-l|}w_kw_l\le C'\sum w_k^2$. Thus for an independent Gaussian $Z$ with covariance $B$, the mixed orthant probability is
$$
 \mathbf E\,p\left(\sqrt{\epsilon/(1-\epsilon)}\,Z\right)
 \le p(0)\exp\left(\frac{\epsilon}{2(1-\epsilon)}\nu^\top B\nu\right)
 \le p(0)^{1-C_J\epsilon}.
$$
Increasing grids to a dense set proves (7) by continuity.

In particular, whenever
$$
             R_A(t)\le(1-\epsilon) R_B(ut)+\epsilon S(t)
                   \qquad(t\ge0),                                    \tag{8}
$$
where $A,B\in J$ are Hurst parameters, Slepian's inequality followed by (7) gives
$$
             \theta(A)\ge (1-C_J\epsilon)u\theta(B).                  \tag{9}
$$
Taking $u=1$, estimates (3), (6) and the uniform derivative bound at zero give (8) with $\epsilon=C'|A-B|$ for sufficiently close parameters in either order. Thus $\log\theta$ is locally Lipschitz, proving also the asserted regularity of $\theta$.

## 4. Speeding up the larger covariance

First take $A=a$, $B=b=1-a$ fixed as in §2. For $u=1+\delta$, $0<\delta<1$, (4) and the derivative estimates in §1 give, for $L\ge1$,
$$
 R_b(ut)-R_a(t)\ge (c_a-C_a(1+L)\delta)\min(t^2,1)e^{-at},
                         \qquad 0\le t\le L.
$$
Here $|R_b'(t)|\le C_a e^{-at}$ for $t\ge1$ by the series in §2. Take $\delta=d_a/(1+L)$ with $d_a$ sufficiently small. On $[0,L]$ the comparison (8) holds by (6). For $t>L$, use $R_a(t)\le R_b(t)$ and (3) to bound $R_a(t)-R_b(ut)\le C\delta e^{-\lambda t}$. Thus by (6) it suffices to take $\epsilon=C'\delta e^{-(\lambda-\kappa)L}$. Fix $L$ so large that $(1-C_J\epsilon)(1+\delta)>1$. Applying (9) gives $\theta(a)>\theta(b)$.

Finally take any $A<B$ in a fixed compact neighborhood $J$ of $1/2$, and write $\eta=B-A$. For any fixed $L\ge1$, as $A,B\to1/2$,
$$
        \frac{R_B(t)-R_A(t)}{\eta}\longrightarrow D(t)
$$
uniformly on $[0,L]$ even after dividing both sides by $\min(t^2,1)$ and extending at zero. This follows from the continuity in §1. By (5) the gap is at least $(c_0/2)\eta\min(t^2,1)e^{-t/2}$ there when both parameters are sufficiently close to $1/2$ depending on $L$. Also $|tR_{1/2}'(t)|\le C(1+L)\min(t^2,1)e^{-t/2}$ on this interval, by the explicit covariance. Hence by the same continuity we can take
$$
             \delta=\frac{d\eta}{1+L},\qquad u=1+\delta
$$
with an absolute $d>0$ small enough to ensure $R_B(ut)\ge R_A(t)$ there, whenever both parameters are sufficiently close to $1/2$ depending on $L$. On $t>L$ the possible deficit is at most $C\eta e^{-\lambda t}$ by (3). Thus (8) holds for $\epsilon=C'\eta e^{-(\lambda-\kappa)L}$ by (6), with $C'$ independent of $L$. Fix $L$ so large that $(1-C_J\epsilon)u\ge1+\delta/2$. Now (9) gives $\theta(A)-\theta(B)\ge \theta(B)\delta/2$, and $\theta(B)$ stays bounded below near $1/2$ by continuity. This proves the claimed local decrease and (1).

See the [source comparison](supporting/fractional/integral-prior.md) for the conditional objection already raised in 2025.

## Prior work and what is new

* **Source question.** The one-sided hypothesis $`\theta(H)=H(1-H)`$ is hypothesis (3b) of [Molchan and Khokhlov, arXiv:math/0310413, p. 3](https://arxiv.org/pdf/math/0310413#page=3), first proposed in [arXiv:math/0212281](https://arxiv.org/abs/math/0212281) (J. Stat. Phys. 114, 2004), and restated as "Hypothesis" in [Molchan (2018), §1](https://arxiv.org/abs/1806.04949).
* **Known ingredients.** The Lamperti identification of $`\theta(H)`$ with the stationary exponent, the existence of that exponent and $`\theta(1/2)=1/4`$ are standard ([Molchan 2018, §2](https://arxiv.org/abs/1806.04949); [Aurzada and Kilian, §1–2, (8)](https://arxiv.org/abs/2007.01254)). The covariance (2) is Molchan's (3.1). The non-strict inequalities $`\theta(H)\ge\theta(1-H)`$ and $`R_H\le R_{1-H}`$ for $`H<1/2`$ are [Molchan 2018, Propositions 1(a) and 2(a)](https://arxiv.org/abs/1806.04949); continuity of $`\theta`$ is [Aurzada and Kilian, Theorem 1](https://arxiv.org/abs/2007.01254). Slepian's inequality and Prékopa's log-concavity theorem are classical. A continuity-in-measure estimate of the same kind as (7), with a non-explicit modulus, is [Feldheim, Feldheim and Mukherjee, arXiv:2112.04820, Lemma 1.3 and Theorem 4](https://arxiv.org/abs/2112.04820).
* **Conditional earlier refutation.** [Molchan, arXiv:2509.10265](https://arxiv.org/abs/2509.10265) (v1 12 September 2025 to v12 14 November 2026) proves the identity $`e(\alpha,H)=e(\alpha+2H-1,1-H)`$ and that $`\alpha\mapsto e(\alpha,H)`$ is non-increasing (Statement 1.3), and states in Consequence 1.4 (v12) that the hypothesis is ruled out *under the assumption* that this function is strictly decreasing; the abstract says the hypothesis is dispelled. No proof of that strictness is given there.
* **What this writeup adds.** An unconditional proof of the strict inequality $`\theta(H)>\theta(1-H)`$ for all $`0<H<1/2`$, local Lipschitz continuity of $`\theta`$, and a linear strict decrease near $`1/2`$, which shows that $`\theta(H)\ne H(1-H)`$ at every $`H\ne1/2`$ in a neighbourhood of $`1/2`$. The new steps are the strict covariance bound (4)–(5), the linear exponent-loss bound (7), and the time-dilation argument of §4. It does not prove strict monotonicity of Molchan's $`e(\alpha,H)`$ in $`\alpha`$, and it does not decide the sign of $`\theta(H)-H(1-H)`$ away from $`1/2`$.

## Reproducibility

The proof uses no computation (computation role: none). The verification campaign recomputed (2), the series expansion of §2, the expansion at zero, (4), (5) and (6) numerically as a sanity check; that check is not bundled and the proof does not depend on it.
