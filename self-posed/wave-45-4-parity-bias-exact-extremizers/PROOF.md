> **ID:** `Wave 45.4` · **Category:** Self-Posed Follow-Up
> **Field:** Number theory and additive combinatorics · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/177985)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Scope & Prior-Work Credit:** Exact maximizers for every target residue at all primes $`p\ge10^6`$, with exponentially small relative error. The sharp exponent $`2G/(\pi\log 2)\approx0.841267`$ is not new: it equals Shparlinski's 2007 upper exponent $`1-\rho\approx0.8413`$ exactly, and the matching lower bound is the Riemann sum of Zaimi's 2014 MathOverflow witness.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-45-4.md)

---

# The exact extremizers of prime-field subset parity bias

**Scope.** [MathOverflow 177985 (2014)](https://mathoverflow.net/questions/177985/) asked for a base-2 exponent $`1/2+o(1)`$ when the marked set has about half the field. The question reports Shparlinski's upper exponent $`0.8413`$, and Zaimi's response has the right Fourier product and central-set witness. The thread's displayed weaker lower estimate by itself does not exceed $`1/2`$, but taking the logarithmic Riemann sum in that same witness does. The new candidate in this note is the **exact maximizer classification for every fixed target residue** at all sufficiently large primes, with exponentially small error for the extremal value. Count this as one exact follow-up, not a second credit for the prior Fourier method or an assertion about arbitrary source subsets.

**Statement.** For a prime $`p`$, $`b\in\mathbb F_p`$ and $`T\subseteq\mathbb F_p`$, the source's bias is

```math
\mathrm{Bias}_b(T)=\Bigl|\#\{D\subseteq\mathbb F_p:\textstyle\sum_{x\in D}x=b,\ |D\cap T|\ \text{even}\}-\#\{D\subseteq\mathbb F_p:\textstyle\sum_{x\in D}x=b,\ |D\cap T|\ \text{odd}\}\Bigr|.
```

For odd primes $`p`$, write $`I_p=\{t\in\mathbb F_p:p/4<t<3p/4\}`$ using representatives from 0 to $`p-1`$, and put $`P_p=\prod_{t\in I_p}|\tan(\pi t/p)|`$. For each $`b\in\mathbb F_p`$, maximize bias over nonempty marked $`T\subseteq\mathbb F_p`$. For every prime $`p\ge10^6`$, the maximizing sets are:
* if $`b=0`$, precisely all multiplicative dilates of $`I_p`$;
* if $`b\ne0`$, the single dilate $`r^{-1}I_p`$ with $`r b=(p-1)/2`$ or $`(p+1)/2`$ in the field. The two choices give the same set since $`I_p=-I_p`$.

The maximum equals $`(4P_p/p)(1+O(e^{-\eta p}))`$ at zero and $`(4P_p/p)(\cos(\pi/p)+O(e^{-\eta p}))`$ otherwise, for an absolute $`\eta>0`$. In particular all these sets have about half the field and the worst-case base-2 exponent is $`2G/(\pi\log 2)\approx0.841267`$, where $`G`$ is Catalan's constant.

## Proof

Let $`\zeta=e^{2\pi i/p}`$. If $`0\in T`$, the bias is zero by toggling 0. Otherwise $`T\ne\varnothing`$; expand the subset product and use additive character orthogonality. Since $`\prod_{t\in\mathbb F_p}(1+\zeta^{rt})=2`$ for $`r\ne0`$ (evaluate $`X^p-1`$ at $`X=-1`$), the signed difference is

```math
\frac2p\sum_{r\ne0}\zeta^{-rb}R(rT),
\qquad
R(S)=\prod_{t\in S}\frac{1-\zeta^t}{1+\zeta^t}.
```

The term $`r=0`$ vanishes. The absolute value of each factor is $`|\tan(\pi t/p)|`$, so the unique maximizing subset for a single term is $`I_p`$.

Two scales for losing weight are needed. Set $`w(t)=\log|\tan(\pi t/p)|`$ for $`t\ne0`$. Then

```math
\log P_p-\log |R(S)|=\sum_{t\in S\triangle I_p}|w(t)|.
```

Every summand is at least $`\pi/(2p)`$: the distances of $`t/p`$ from $`1/4`$ and $`3/4`$ are at least $`1/(4p)`$, and on each side of the pole the absolute derivative of $`\log|\tan \pi x|`$ is at least $`2\pi`$. Also, for any fixed $`0<\alpha<1`$, if $`|S\triangle I_p|\ge\alpha p`$ then the loss is at least $`\eta_\alpha p`$ for large $`p`$. Indeed, outside neighborhoods of radius $`\alpha/16`$ of the two zeroes, $`|w|\ge 2\pi\alpha/16`$, while inside lie at most $`\alpha p/4+4`$ grid points.

Next, any two dilates $`r^{-1}I_p`$ and $`s^{-1}I_p`$, with $`s\ne\pm r`$, differ in at least $`\kappa p`$ points for some absolute $`\kappa>0`$. By dilation it suffices to compare $`I_p`$ with $`uI_p`$, $`u\ne\pm1`$, and use the Fourier coefficient at frequency 1. For the consecutive interval $`I_p`$, of length $`m=p/2+O(1)`$, the coefficient at 1 has modulus $`|\sin(\pi m/p)|/\sin(\pi/p)\sim p/\pi`$. The coefficient for $`uI_p`$ has modulus at most $`1/\sin(2\pi/p)\sim p/(2\pi)`$, by the geometric series and $`u\ne\pm1`$. Their difference in modulus is a lower bound on the symmetric difference.

Consequently any marked set $`T`$ is within $`\kappa p/3`$ of at most one pair of dilates indexed by $`\pm r`$. Every term outside that pair is exponentially smaller than $`P_p`$. If there is no such pair, all terms are exponentially smaller. The factor $`p`$ from summing discarded terms is absorbed into a smaller absolute $`\eta>0`$. If $`T`$ is not itself a dilate, even the one possible large pair has sum in absolute value at most $`2P_p e^{-\pi/(2p)}`$. Thus every nondilate has bias at most

```math
\frac{4P_p}{p}\left(e^{-\pi/(2p)}+O(e^{-\eta p})\right).
```

For $`T=r^{-1}I_p`$, the terms at $`r,-r`$ have $`R(rT)=R(-rT)=P_p`$: pair up $`t,-t`$, and the corresponding factors are nonzero conjugates. Its bias is therefore

```math
\frac{4P_p}{p}\left(|\cos(2\pi rb/p)|+O(e^{-\eta p})\right)
```

uniformly in $`r,b`$. At $`b=0`$, dilates have exactly equal bias since dilation preserves subset sums equal to zero. At $`b\ne0`$, the best absolute cosine is $`\cos(\pi/p)`$, attained only at $`rb=(p\pm1)/2`$; the next value is $`\cos(2\pi/p)`$. The best dilate beats every nondilate by a gap of order $`1/p`$ inside the parentheses, and every other dilate by a gap of order $`1/p^2`$, so the exponential error cannot affect the classification.

Finally the shifted grid, of mesh $`1/p`$, gives

```math
p^{-1}\log P_p\longrightarrow
\int_{1/4}^{3/4}\log|\tan\pi x|\,dx
=\frac2\pi\int_{\pi/4}^{\pi/2}\log(\tan t)\,dt
=\frac{2G}{\pi}.
```

The only singularity is logarithmic and the grid avoids it by at least $`1/(2p)`$; summing the decreasing logarithmic envelope in a radius $`\delta`$ contributes $`O(\delta\log(1/\delta)+(\log p)/p)`$ after normalization. The final integral is the usual Catalan integral by substituting $`t\mapsto\pi/2-t`$, then substituting $`y=\tan t`$ on $`[0,\pi/4]`$ and expanding $`1/(1+y^2)`$.

## Prior work and what is new

- **Fourier reduction and witness.** G. Zaimi's answer to [MathOverflow 177985](https://mathoverflow.net/q/177985) (August 2014) gives the formula $`\frac2p\sum_r\zeta^{-rb}R(rT)`$, the observation that $`0\in T`$ forces bias $`0`$, and the witness $`T=I_p`$ at $`b=0`$ with $`\mathrm{Bias}\ge 2^{cp}`$.
- **Sharp exponent.** The upper exponent $`0.8413`$ quoted in the question comes from I. E. Shparlinski, *Bounds on the Fourier coefficients of the weighted sum function*, Inform. Process. Lett. 103 (2007) 83–87, [doi:10.1016/j.ipl.2007.02.011](https://doi.org/10.1016/j.ipl.2007.02.011). The bound there is on the Fourier coefficients of the Savický–Žák weighted sum function: $`\max|\hat g|\le2^{(-\rho+o(1))p}`$ with $`\rho=\frac{4}{\pi\log2}L(\pi/4)`$, $`L(x)=-\int_0^x\log\cos\theta\,d\theta`$ (as quoted in J. Li and C. Luo, Inform. Process. Lett. 116 (2016) 331–336, [arXiv:1412.6268](https://arxiv.org/abs/1412.6268), §5). Since $`L(\pi/4)=\frac\pi4\log2-\frac G2`$, we get $`1-\rho=2G/(\pi\log2)`$ exactly. So the exponent above is Shparlinski's exponent, and the Riemann sum of Zaimi's witness shows that it is sharp. Neither source states this explicitly, but it is a two-line consequence of them, and this note does not claim it as new. Li–Luo's Conjecture 5.3 (max Fourier coefficient $`2^{(-\rho+o(1))m}`$ for their simplified function) is about $`\hat g`$, not the bias, and is not addressed here.
- **What is new here:** uniform control of every frequency other than the dominant pair, which gives the exact set of maximizers for each residue $`b`$ (all dilates of $`I_p`$ at $`b=0`$; the single dilate with $`rb\equiv(p\pm1)/2`$ otherwise) and the maximum up to a factor $`1+O(e^{-\eta p})`$, with the explicit threshold $`p\ge10^6`$.

Searches (December 2026): the question, answer and comments; arXiv, zbMATH and the Zenodo API for the weighted sum function, subset-sum parity bias in prime fields and the question number. No other work giving the maximizers was found. This is a negative search result, not a priority claim.

## Replays

Exhaustive enumeration up to prime 19 records genuine small-prime exceptions, so the theorem is intentionally eventual. For primes 23, 31, 43 and 61, every nondilate within three edits of the central set (54,751 nonempty candidates before excluding any dilates) loses strictly at every residue to a suitable dilate in exact integer subset-sum dynamic programming. Dilation covers the corresponding neighborhoods around every dilate. Additional exact checks on the predicted central-set value and its strongest nonzero residue run through prime 1009. These are checks of the proof, not a claim that the eventual theorem starts at 23.

*Verification campaign note.* The proof uses no computation (role: none); the threshold $`p\ge10^6`$ is analytic. The replays described in this section are not bundled with the entry. As an independent sanity check, the review computed $`\mathrm{Bias}_b(T)`$ for **every** $`T\subseteq\{1,\dots,p-1\}`$ and every $`b`$ at $`p\in\{3,5,7,11,13,17,19,23\}`$ (floating-point Fourier formula with relative tolerance $`10^{-9}`$; biases are integers, and the $`b=0`$ values $`116,312,2400,6884,58420`$ for $`T=I_p`$ agree with an exact subset-sum DP). The stated classification holds exactly for $`p=11,13,17,19,23`$ and fails only for $`p=3,5,7`$.

## A conservative explicit threshold

The proof gives the classification for every prime $`p\ge10^6`$, without any enumeration. For $`p\ge11`$, the interval length is $`(p\pm1)/2`$; the frequency-1 magnitude is at least $`0.98p/\pi`$, while any other nonzero frequency except $`-1`$ is at most $`p/(1.8\pi)`$, using $`\sin x\ge x-x^3/6`$ at $`x=2\pi/p`$. Thus take $`\kappa=1/10`$. For $`\alpha=1/30`$, the neighborhoods of radius $`1/480`$ contain at most $`p/120+4`$ grid points, leaving at least $`p/80`$ discrepant points outside for $`p\ge320`$. The discarded Fourier terms, normalized by $`4P_p/p`$, contribute in absolute value at most

```math
(p/2)e^{-\pi p/19200}<p^{-2}\qquad(p\ge10^6).
```

The displayed strict inequality holds at $`10^6`$ and remains true since $`\pi p/19200-3\log p+\log 2`$ is increasing there. For such $`p`$, $`\cos(\pi/p)-e^{-\pi/(2p)}>1/p`$, by the quadratic Taylor inequalities. Also $`\cos(\pi/p)-\cos(2\pi/p)\ge6/p^2`$, from $`2\sin(3\pi/(2p))\sin(\pi/(2p))`$ and $`\sin x\ge2x/\pi`$ on $`[0,\pi/2]`$. Both gaps exceed twice the error bound.
