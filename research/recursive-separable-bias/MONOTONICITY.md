# Strict bias monotonicity for the recursive separable LIS exponent

This proof uses R056's two-sided power-law bounds and R013's stationary Yule limit. The dilation lemma reuses the blow-up separation method of R013 §§2–3 to compare different sign biases.

**Proposition.** For the recursive separable permutations of Féray–Rivera-Lopez, the exponent $`\beta(p)`$ for LIS, with $`p`$ the probability of a positive (direct-sum) split, is continuous and strictly increasing on $`0<p<1`$. Together with the [endpoint estimates](ENDPOINTS.md), this is a continuous bijection from $`(0,1)`$ to $`(0,1)`$. This does not assert differentiability or give an explicit formula.

## 1. Setup

Let $`T_t^{(b)}X`$ denote the unnormalized weighted score law on the rate-one binary Yule tree of duration $`t`$, with iid nonnegative leaf weights of law $`X`$ and independent positive signs of probability $`b`$. This is a homogeneous, order-preserving semigroup both for stochastic domination and for increasing convex order. Indeed the score on any fixed signed tree is the maximum of sums over its allowed chains, hence increasing and convex in each leaf argument, and replacing independent leaf weights gives the order comparisons. Write $`X\preceq Y`$ for increasing convex order, equivalently $`\mathbf E(X-z)_+\le\mathbf E(Y-z)_+`$ for every $`z\ge0`$, including $`z=0`$ for the means. A strict comparison means $`\preceq`$ but not equality in distribution.

For $`p\in(0,1)`$, [R013/P5g](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/d91c67acd3553d9cb7e016c872d8412f7b0e637d/projects/monotone-subsequences-of-walks/p5g-separable-permutations.md) gives a unit-mean nonnegative $`X_p`$ with finite exponential moments near zero and
```math
 T_t^{(p)}X_p\overset d=e^{\beta(p)t}X_p.
```
Its support contains every positive real number. To verify this directly, start from any positive support point. On an all-positive top tree of fixed positive duration and any specified positive number of leaves, all inputs can be near that point, giving arbitrarily large points in the stationary rescaled support. On a single-leaf top tree, positive time rescales each support point by $`e^{-\beta(p)t}`$; this produces every smaller positive point.

If $`X`$ has an exponential upper tail then for each fixed $`b>0`$,
```math
 \mathbf E T_t^{(b)}X\le C_{X,b}e^{\beta(b)t}.
 \tag{1}
```
Condition on the physical size $`n`$. The weight of an increasing chain is the integral of the numbers of members above each threshold $`z\ge0`$. Bound it by the integral of the respective optimal scores. Given the count $`K_z`$ of above-threshold leaves, their indices are a uniform independent subset, with the recursive separable law at size $`K_z`$ by [Féray–Rivera-Lopez, Proposition 3.10](https://arxiv.org/abs/2306.04278). The expected threshold integral is bounded by
```math
 C_b n^{\beta(b)}\int_0^\infty \Pr(X>z)^{\beta(b)}\,dz
```
using [R056/P5f, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/d91c67acd3553d9cb7e016c872d8412f7b0e637d/projects/monotone-subsequences-of-walks/p5f-ultra-fat-tails.md) and Jensen. Average in the geometric size, using $`\mathbf EN_t^{\beta(b)}\le e^{\beta(b)t}`$.

## 2. Strict domination produces a dilation at some positive time

**Lemma.** Fix $`b\in(0,1)`$. Suppose $`X\preceq Y`$ strictly, with positive means and some finite exponential moments, and $`Y`$ has full support on the positive half-line. Then some $`s>0`$ and $`c>1`$ satisfy
```math
 cT_s^{(b)}X\preceq T_s^{(b)}Y.
 \tag{2}
```

First, for every $`t>0`$ the inequality between the two stop-loss expectations after $`T_t^{(b)}`$ is strict at every threshold $`z\ge0`$. In fact strictness of the original stop-loss inequality holds on a nonempty open interval $`(a,d)\subset(0,\infty)`$ by continuity. Condition on a two-leaf top tree, and evaluate the last replacement with the other weight already of law $`Y`$. At a positive split the effective threshold on the replaced weight is $`z-Y`$; at a negative split it is $`\max(z,Y)`$, since
$`(\max(w,Y)-z)_+=(w-\max(z,Y))_++(Y-z)_+`$.
At least one of the thresholds has positive probability of entering $`(a,d)`$, using the full support of $`Y`$ (positive split if $`z>a`$, negative split if $`z<d`$). Other replacements or larger trees preserve the non-strict order.

Next fix $`r>0`$ small enough that both input laws have finite moments at some parameter strictly greater than $`r`$. Let $`M_X(t)=\mathbf E\exp(rT_t^{(b)}X)`$, and similarly $`M_Y`$. The finiteness interval begins with a nonempty interval because the all-plus sum over a positive geometric number of weights dominates. These moments are nondecreasing in $`t`$: an extra top tree starts with iid input weights and its weighted score stochastically dominates one weight, and then the semigroup preserves the order. On their intervals of finiteness the first-split equation gives
```math
 M'=-M+b M^2+(1-b)\mathbf E \exp(r\max(Z,Z'))
```
where $`Z,Z'`$ are iid evolved weights. Hence
$`bM(M-1)\le M'\le bM^2+M`$.
These inequalities and $`M(0)>1`$ show that the lifetimes $`\tau_X,\tau_Y`$ are finite, and $`M`$ tends to infinity at its lifetime: a bounded value along times approaching the lifetime could be propagated a uniform additional time using the upper geometric sum bound. Applying the differential estimate to $`1/M`$ gives $`M(t)\sim1/[b(\tau-t)]`$.

By increasing convex order $`\tau_Y\le\tau_X`$. Also $`M_Y(0)>M_X(0)`$, because
$`e^{rx}=1+rx+\int_0^\infty r^2e^{rz}(x-z)_+\,dz`$.
With both moments finite, the difference $`\Gamma=M_Y-M_X`$ obeys
```math
 \Gamma'\ge[b(M_X+M_Y)-1]\Gamma,
```
since the exponential of a maximum also preserves the increasing convex comparison in each input. If the lifetimes were equal, the reciprocal asymptotic bounds the coefficient below by $`3/(2(\tau-t))`$ near that time. This would give $`\Gamma\gtrsim(\tau-t)^{-3/2}`$, contradicting $`\Gamma\le M_Y=O((\tau-t)^{-1})`$. Thus $`\tau_Y<\tau_X`$.

Choose $`\tau_Y<s<\tau_X`$ and $`\delta>0`$ with $`s-\delta>\tau_Y`$. At time $`s`$ the $`X`$-moment is finite at some $`r_2>r`$. To justify this openness without assuming a blow-up time theorem, bound the $`X`$-moment at parameter $`r`$ on $`[0,s]`$ by $`B`$ and subdivide into steps of length $`u`$ with $`2B(1-e^{-u})<1`$. At time zero the moment is finite on a right neighborhood of $`r`$. At each subdivision, use finiteness and hence continuity at $`r`$ from that neighborhood to choose a possibly smaller parameter $`>r`$ with the moment at the previous step less than $`2B`$; the all-plus geometric sum bound then propagates finiteness. A finite number of steps reaches $`s`$.

Fix $`r<r_1<r_3<r_2`$. Because the $`Y`$-moment at $`s-\delta`$ diverges at $`r`$, for arbitrarily large $`a_0`$ one has $`\Pr(T_{s-\delta}^{(b)}Y>a_0)\ge e^{-r_1 a_0}`$ (otherwise that moment would be finite). Choose such an $`a_0`$ sufficiently large. In the top tree of length $`\delta`$ require $`m=\lfloor z/a_0\rfloor+1`$ leaves, all signs positive and all attached weights above $`a_0`$. It follows that
```math
 \Pr(T_s^{(b)}Y>z)
 \ge e^{-\delta}\big[b(1-e^{-\delta})\big]^{m-1}e^{-r_1m a_0}
 \ge C e^{-r_3 z}.
```
Here choose $`a_0`$ large enough that $`r_1+a_0^{-1}|\log[b(1-e^{-\delta})]|<r_3`$, and absorb the rounding into $`C>0`$. On the other hand, the tail of $`T_s^{(b)}X`$ is at most $`C' e^{-r_2z}`$. For any fixed $`c_0>1`$ with $`r_2/c_0>r_3`$, integration gives the strict stop-loss inequality at all sufficiently large thresholds for every $`c\in[1,c_0]`$. On the remaining compact interval the strict stop-loss difference at $`c=1`$ is a continuous positive function from the first paragraph. The scaling replacement has uniform effect at most $`(c-1)\mathbf E T_s^{(b)}X`$ on these tests. Choose $`c>1`$ small enough to preserve that margin; this proves (2).

## 3. Application

Take $`0<p<b<1`$, put $`X=X_p`$, and fix $`u>0`$. Set $`Y=e^{-\beta(p)u}T_u^{(b)}X`$. Couple trees and leaf weights, with higher positive-sign probability by thresholding the same uniform marks. Replacing a maximum by a sum cannot decrease the score. Thus $`Y`$ dominates $`X=e^{-\beta(p)u}T_u^{(p)}X`$ stochastically, and strictly: a two-leaf tree with the one sign flipped from negative to positive, and both weights positive, has positive probability. The single-leaf event gives $`Y`$ full support from that of $`X`$. It has a finite exponential moment near zero by all-plus geometric summation. Apply (2) at bias $`b`$, then use $`T_s^{(b)}X\ge_{\rm st} T_s^{(p)}X=e^{\beta(p)s}X`$. This gives, with $`v=u+s`$,
```math
 T_v^{(b)}X=e^{\beta(p)u}T_s^{(b)}Y\ \succeq\
 c e^{\beta(p)v}X .
```
Iterating order preservation and homogeneity yields $`\mathbf E T_{kv}^{(b)}X\ge c^k e^{k\beta(p)v}`$. Compare (1) to conclude $`\beta(b)\ge\beta(p)+(\log c)/v>\beta(p)`$.

Finally, for each size $`m`$, $`a_m(p)=\mathbf E L_m(p)`$ is a continuous polynomial in $`p`$ (average over finitely many priority rankings and sign patterns). The two-sided power bracket in R056 is
```math
 \frac{\log(a_m(p)/4)}{\log m}\le\beta(p)\le
 \frac{\log(C_p a_m(p))}{\log m},\qquad C_p=\frac{56}{1-2^{-p}}.
```
Its width vanishes uniformly on each compact subinterval of $`(0,1)`$, so $`\beta`$ is continuous. The limits $`0`$ and $`1`$ are from the separate endpoint note (at the right, even $`p\le\beta(p)\le1`$ suffices).

The exact Brownian-separable exponent of [Adhikari–Borga–Budzinski–Da Silva–Sénizergues](https://arxiv.org/abs/2506.19123) is already known to be continuous and strictly increasing, but in a singular, different permuton law and with a different rare-bias endpoint. No independent proof for the recursive exponent was found in bounded primary/preprint searches. The comparison lemma reuses R013 machinery, so this should be considered a companion to the bias endpoints, not an extra solve or an independently different result.
