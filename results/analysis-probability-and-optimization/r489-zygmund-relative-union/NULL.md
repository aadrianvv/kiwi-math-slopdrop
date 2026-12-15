# Minimal relative multiplicity on a compact null set

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r489.md). This is not peer review or formal verification.

Companion to [POSITIVE.md](POSITIVE.md), called the positive construction below. We keep the same convention of normalized Lebesgue measure on the circle.

**Theorem.** Given any $\omega(n)\to+\infty$, there exist a strictly decreasing positive convex sequence $\epsilon_n\to0$ with
$$
 \sum_{n\ge1}\frac{\log(1/\epsilon_n)}{n^2}<\infty,\qquad
 \epsilon_n\le\omega(n)/\sqrt n\quad\text{eventually},
$$
a compact set $K$ of **Lebesgue measure zero**, and a probability measure $\mu$ with support $K$ and $|\widehat\mu(n)|=O(\epsilon_{|n|})$, such that **every proper closed subset of $K$ is a $U(\epsilon)$-set**.

In particular two disjoint closed null sets can each have relative uniqueness while their union does not. Indeed, the decay excludes finite support (or any atom by the Wiener average), and the null set can be split into two nonempty relatively clopen pieces. For example, take two complementary open arcs separated by two points off $K$, each arc meeting $K$.

[Körner, 1978, Theorem 1.2′](https://www.numdam.org/item/10.5802/aif.705.pdf#page=3) already gives a full-circle obstruction to localization; we need a proper *null* support. The classical Ivašev–Musatov existence of positive measures with small Fourier coefficients on compact null sets is an **input**, not the conclusion in question. The additional requirement is that every nonzero distribution with the same bound supported on $K$ has support precisely $K$. We choose the envelope, not an arbitrary prescribed one, and do not claim the uniform $O(1/\sqrt n)$ endpoint.

## 1. A compression device

For every $\nu>0$ there is a probability $\sigma$ of compact null support with
$$
 |\widehat\sigma(n)|\le\nu(1+|n|)^{-1/2}\qquad(n\ne0).
 \tag{1}
$$
Indeed use [Körner, Theorem 1.1](https://www.numdam.org/item/10.5802/aif.705.pdf#page=2) with the decreasing sequence $((1+n)\log(2+n))^{-1/2}$, whose squares have divergent sum and which satisfies the dyadic comparability hypothesis. Normalize to mass one and average finitely many translates by the multiples of $2\pi/L$. This preserves compact null support, kills all frequencies not divisible by $L$, and yields (1) for large $L$ by the extra logarithm.

Thus for any fixed smooth nonnegative $b$ and any $\tau>0$ one can construct a smooth nonnegative $f$ with support of arbitrarily small measure, contained in $\mathrm{supp}\,b$, with
$$
 |\widehat f(n)-\widehat b(n)|\le\tau(1+|n|)^{-1/2}\qquad(n\in\mathbb Z).
 \tag{2}
$$
Take $f=b(\sigma*\rho)$, with $\rho$ a smooth nonnegative integral-one bump supported sufficiently near zero to give the support bound, and
$\nu(1+\sum_k\sqrt{1+|k|}\,|\widehat b(k)|)<\tau$.
The Fourier convolution for $f-b$ involves only $n-k\ne0$, since $\widehat{\sigma*\rho}(0)=1$. Use
$$
 \frac{\sqrt{1+|n|}}{\sqrt{1+|n-k|}}\le\sqrt{1+|k|}
$$
to obtain (2) uniformly, including all old low modes. This is not an assertion that $b$ preserves the final envelope as a multiplier.

## 2. Inserting a new stage

Use the positive construction, but insert a compression stage after each of its double-root stages (called rigidity stages). Write $M$ for the degree just reached by a rigidity stage, $P\ge0$ for its output, $q$ for its envelope height at $M+1$ and $G$ for its old and new gaps together. Thus
$$
 \int P\le2,\qquad \int_G P<q/100,\qquad
 \#\partial G\le 10(M+1).
$$
The incoming slope magnitude at $M+1$ is at least $M^{-3/2}$ by §4 of the positive construction. Require $q\le (M+1)^{-6}$ at each such stage, possible since $q=\lambda e^{-\lambda}$ and $M=\lceil C_2\lambda\rceil$ with $C_2$ fixed before choosing $\lambda$. All degrees after the initial one can be taken arbitrarily large.

Take $b=P\xi$ where $0\le\xi\le1$ is smooth, zero near $\overline G$, one off a sufficiently small collar of $G$, and monotone on the transition intervals. Then
$$
 \|b-P\|_1<q/80,\qquad
 |\widehat b(n)|\le C_*(M+1)^2/|n|\quad(n\ne0)
 \tag{3}
$$
with an absolute $C_*$. Indeed $\|P\|_\infty\le 2(2M+1)$, $\|P'\|_\infty\le M\|P\|_\infty$ and the variation of $\xi$ is $O(M+1)$.

At compression stage $j$ use (2) with $\tau=q/1000$. Choose the support small enough to cover it by the interiors of finitely many disjoint nondegenerate closed arcs of total measure below $2^{-j}$, all off $\overline G$. This is possible because the support is compact and away from $\overline G$, and the neighborhood of the null support in §1 can be made arbitrarily small. Call the complement of the closed arcs $G'$, so $G\subset G'$ and $f=0$ on $G'$. We may always include a short additional closed arc in either open semicircle in which one is needed, using spare measure and the available open components off $\overline G$. In rigidity stages retain an open interval in each semicircle by making the total new hole length less than the length of a chosen old clear interval there. Alternatively, the two-semicircle convention can be omitted, since the positive construction uses arbitrary testing arcs.

Only now choose $N\ge2M+2$ arbitrarily large. Let $T$ be the symmetric degree-$N$ truncation of $f$, plus $N^{-10}$; take $N$ so large that the uniform truncation error is below $N^{-10}$. Then
$$
 T\ge0,\qquad \int_{G'}T<q'/100,\qquad
 q'=(N+1)^{-6},\qquad\#\partial G'\le10(N+1).
$$
By (2) and (3) all coefficients at $|n|\le M$ change by less than $q/50$. We require also $q'<q/4$.

## 3. Fitting the same convex envelope

For $M+1\le n\le N+1$ put $u=n-M-1$, $D=N-M$, $R=C_3(M+1)^2/q$ with $C_3$ sufficiently large and absolute. Use
$$
 \epsilon_n=q'+(1-u/D)\left[
 \frac{3q/4-q'}{1+u/R}+
 \frac{1}{\sqrt{16/q^2+u}}\right].
 \tag{4}
$$
This is decreasing and convex on the real segment, since each bracket term is positive, decreasing and convex. It joins $q$ to $q'$. At the initial endpoint the slope magnitude is at most
$$
 q/D+q/R+q^3/128 < M^{-3/2}
$$
for large $M$ and then large $N$. At the final endpoint it is at least $1/(D\sqrt{16/q^2+D})\ge \tfrac12 N^{-3/2}$ for large $N$. Thus the join with the preceding rigidity stage is convex. So is the join with the next rigidity stage: by §4 there the initial slope magnitude is at most $q'/D_{\rm next}+q'/R_{\rm next}$ with $R_{\rm next}=C_3(N+1)^2/q'$, and $D_{\rm next}$ can be as large as desired.

For $M<|n|\le N$ we have
$$
 |\widehat T(n)|\le\epsilon_{|n|}/4 .
 \tag{5}
$$
Indeed, use $u=|n|-M-1$. For $u\le D/2$ the error term (2) is at most $1/250$ times $(16/q^2+u)^{-1/2}$, because $16+q^2u\le16(1+|n|)$. Also $|\widehat b(n)|\le\min(q/80,C_*(M+1)^2/|n|)$ by (3). For $u\le R$ this is at most $1/8$ times $(3q/4-q')/(1+u/R)$ by the first bound; for $u>R$ the same follows by the second bound and taking $C_3\ge32C_*$. Include the factor $1-u/D\ge1/2$. For $u>D/2$, $f$ was fixed before $N$ and its Fourier tail is rapidly decreasing, so $|\widehat f(n)|\le q'/4$ throughout this range for large $N$.

Throughout (4),
$$
 \sqrt n\,\epsilon_n
 \le q'\sqrt{N+1}+q\sqrt{M+1}+\sqrt{C_3q}\,(M+1)+1,
$$
since $16/q^2\ge M+1$. This is uniformly bounded for compression stages. On the first half of the segment $\epsilon_n\ge q/(4(1+u/R))$, and the second half has $\epsilon_n\ge q'$. Hence the contribution to the logarithmic sum is at most
$$
 C\frac{\log(4/q)+\log(M+2)}{M+1}
   +C\frac{\log(N+2)}{N+1}.
$$
The first term is summable over the rigidity outputs since $M=\lceil C_2\lambda\rceil$ with $C_2\ge2^j$ and the degrees at least double. The second terms are likewise summable. The logarithmic and $\omega$ bounds on rigidity segments themselves still follow from their §4: the incoming $q'$ there now has size $(N+1)^{-6}$, which more than suffices in their estimates.

## 4. Limit and uniqueness

At the initial stage use the data of §7 of the positive construction. Apply successively a rigidity stage and a compression stage for each $j=1,2,\ldots$. There is no longer an upper bound $1/4$ on old gap measure: it was only for retaining a large final set. The estimates for a rigidity stage use that the gaps form a nonempty finite union of arcs with disjoint closures and an open interval left over, and that the old polynomial has integral below $q/100$ on the gaps. The collar and test constants can depend arbitrarily on that stage's old data. At most $2N$ new endpoints are added in a rigidity stage of degree $N$, so the endpoint bound is preserved by doubling. Intersect the nested closed complements to obtain $K$; the compression stages force measure zero.

At every stage the changes in old coefficients are less than $q/50$, new coefficients obey (5) or its rigidity analogue, and successive heights decrease at least by factors of four. Hence the mass stays within $1/10$ of one (justifying the bound $\int P\le2$ by induction), and the polynomials as positive densities converge weakly to a positive nonzero measure with the required coefficient bound: the total later change after any stage is at most $q'/30$ where $q'$ is its output height. The gap-integral bounds imply support in $K$; normalize the limit to mass one.

Finally **only rigidity stages are used to test distributions**. In the $j$th such stage test the first $j$ basis arcs as in §7 of the positive construction. An arc meeting $K$ has an open subarc off the closure of the current old gaps, even if the point in $K$ is an endpoint: finitely many gaps with disjoint closures leave an open interval on at least one side. Thus a nonzero admissible distribution supported on a proper closed subset would face the missing-arc estimate (10) there at every sufficiently late rigidity stage. The cutoffs and endpoint-bump argument of that section apply unchanged: for the old degree $M$ and height $q$ entering these stages $(M+1)q\to0$, the collar widths can be made arbitrarily small, and the new degree is chosen after every test and cutoff is fixed. Each Fourier coefficient must vanish, a contradiction. In particular the limit measure has support all of $K$. $\square$
