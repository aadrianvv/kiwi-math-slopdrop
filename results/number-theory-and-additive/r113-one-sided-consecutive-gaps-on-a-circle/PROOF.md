# Sharp one-sided bounds for consecutive gaps on a circle

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r113.md)

Given an infinite sequence of distinct points of the unit circle of circumference one, denote the longest and shortest sums of $`r`$ consecutive gaps after $`n`$ insertions by $`M_n^{(r)},m_n^{(r)}`$. For each $`r`$ take the infimum $`A_r`$ of $`\limsup_n n M_n^{(r)}`$ and the supremum $`a_r`$ of $`\liminf_n n m_n^{(r)}`$ over sequences.

**Theorem.** For all sufficiently large $`r`$,

```math
 A_r-r\asymp r-a_r\asymp \log r .
```

De Bruijn and Erdős (1949, §6) conjectured divergence of both differences and of the corresponding normalized ratio excess. We follow [K, §1] in interpreting the first two quantities in their closing display with spans normalized by their mean, i.e. $`r(A_r/r-1)`$ and $`r(1-a_r/r)`$. This corrects an apparent omission of the divisors $`r`$ in that display given the definitions in their §1. Korsky [K, v2, Theorem 1.1] gave a proof of all three qualitative divergences for distinct points, with lower bounds of order $`\sqrt{\log r}`$ for the two differences and the sharp order $`\log r`$ for the normalized ratio excess. The upper bounds here follow from the ratio construction of Clément and Steinerberger [CS, Theorem 2], since the average span is $`r/n`$ and hence

```math
 \max(nM_n^{(r)}-r,r-nm_n^{(r)})
 \le r(M_n^{(r)}/m_n^{(r)}-1).
```

We sharpen the two one-sided lower bounds. The key is to test a moving interval count with a **positive** Riesz product of Haar perturbations adapted to its stationary endpoint. The other endpoint moves rapidly enough to cancel its contribution after smoothing off a slowly varying part. We give all details of the lower bounds.

## 1. Moving intervals

Fix $`r`$ large and a power of two $`N\ge r^2`$. Abbreviate $`M_n=M_n^{(r)}`$ and $`m_n=m_n^{(r)}`$. Suppose for some $`0\le B\le \log r`$ that one of the following holds throughout $`N/2\le n\le 2N`$,

```math
 nM_n\le r+B,\qquad\text{or}\qquad nm_n\ge r-B.
```

We prove $`B\gg \log r`$ in either case. This finite assertion implies both lower bounds by applying it to arbitrarily large dyadic $`N`$.

Scale the circle to circumference $`N`$, with point coordinates $`y_j\in[0,N)`$. For $`1/2\le t\le2`$, write $`n=\lfloor Nt\rfloor`$ and let

```math
 F(t,x)=\#\{j\le n:y_j<x\}-(n/N)x \quad (0\le x<N),
```

extended periodically. Set $`q=r+B+1`$ in the first case and $`q=r-B-1`$ in the second, and write

```math
 p(t)=q/t,\qquad D(t,x)=F(t,x+p(t))-F(t,x).
```

In the first case $`np(t)/N\ge r+B`$, since $`q/(Nt)\le1`$, so every interval of length $`p(t)`$ contains at least $`r`$ points up to endpoint conventions. Indeed, start at the point preceding its left endpoint and move forward $`r`$ places. In the second case $`np(t)/N\le r-B`$ and each such interval contains at most $`r`$ points almost everywhere. Consequently

```math
 D\ge -(B+1)\quad\text{in the first case},\qquad
 D\le B+2\quad\text{in the second}.
```

With $`\|\cdot\|_1`$ using measure $`dx/N`$ on the circle, the zero mean of $`D`$ gives

```math
 \|D(t,\cdot)\|_1\le 2(B+2). \qquad\text{(1)}
```

## 2. Smoothing

Write $`\Delta_b f(x)=f(x+b)-f(x)`$, $`P_b f=b^{-1}\int_0^b f(x+u)\,du`$, and $`F_t=F(t,\cdot)`$. Let $`L=\sqrt r`$, $`J=\lceil\sqrt L\rceil`$. For $`1\le t\le 2`$ we claim

```math
 \|\partial_x P_L F_t\|_1=\|\Delta_L F_t\|_1/L\ll (B+2)/\sqrt L. \qquad\text{(2)}
```

In fact

```math
 \|\Delta_L(F_t-F_s)\|_1\le 2L(|t-s|+1/N)
```

by summing over the inserted points, each contributing the difference of an interval indicator of length $`L`$ and its mean. For each $`0\le u\le p(t)`$, choose $`s`$ by $`p(s)=p(t)+u/J`$, so $`1/2\le s\le t`$ and $`t-s\le 2/J`$. Put $`H=\Delta_L F_t`$. By (1),

```math
 \|\Delta_{Jp(t)} H\|_1\ll J(B+2),
 \qquad
 \|\Delta_{Jp(s)} H\|_1\ll J(B+2)+L/J.
```

The second estimate first applies the same telescoping bound to $`\Delta_L F_s`$, then changes the time to $`t`$ in the two endpoint terms only. Subtracting these translates shows $`\|\Delta_u H\|_1\ll (B+2)\sqrt L`$. Average over $`u`$ to bound $`\|H-P_{p(t)}H\|_1`$ likewise. Since

```math
 P_{p(t)}H=(L/p(t)) P_L D(t,\cdot),
```

(1) proves (2).

The remainder $`G_t=F_t-P_L F_t`$ satisfies

```math
 \sup_{1\le t\le2}\|G_t\|_1+
 \mathrm{Var}_{[1,2]}(G_t;L^1)\ll L. \qquad\text{(3)}
```

Indeed, the contribution of a single point to $`G_t`$ is the negative average of its discrepancy increments $`\Delta_u`$ over $`0\le u\le L`$, with norm at most $`L/N`$. Sum over at most $`2N`$ points.

## 3. Empty rectangles

Use the pairing $`\langle f,g\rangle=\int_1^2\int_0^N fg\,dx\,dt/N`$. Put $`W=r^{1/8}`$ and take the $`m=1+\lfloor\log_2 W\rfloor`$ widths $`w_i=2^i`$, $`0\le i<m`$. For each $`i`$ tile $`[1,2)\times[0,N)`$ by dyadic rectangles of width $`w_i`$ and time length $`h_i=1/(8w_i)`$. A rectangle is empty if its interior contains none of the $`(j/N,y_j)`$ with $`N<j\le2N`$. At least $`7/8`$ of each tiling by area is empty. Write $`H_I`$ for the function supported on $`I`$ equal to $`-1`$ on its first half and $`+1`$ on its second. Set

```math
 f_i=\sum_{I\times K\text{ empty at }i} H_I(t) H_K(x).
```

For each nonempty subset $`S`$ of the indices let $`f_S=\prod_{i\in S} f_i`$. It is a sum on disjoint empty rectangles of signed Haar products of width $`w_{\min S}`$ and time length $`h_{\max S}`$. Indeed the narrowest spatial interval and shortest time interval are unique, and all coarser Haar signs are constant there. In particular $`f_S`$ has zero spatial mean for each $`t`$.

Let $`F^*(t,x)=\#\{j\le \lfloor Nt\rfloor:y_j<x\}-tx`$ on our rectangle. On each empty rectangle every counting summand depends on at most one variable almost everywhere. Thus only $`-tx`$ contributes, with integral against $`H_I H_K`$ equal to $`-|I|^2|K|^2/16`$. It follows that

```math
 \langle -F^*, f_i\rangle\ge \frac{7}{8\cdot128},\qquad
 |\langle F^*,f_S\rangle|\le 2^{\min S-\max S}/128. \qquad\text{(4)}
```

The error from replacing $`F^*`$ by $`F`$ in these pairings is at most $`W/N`$, by spatial mean zero on each width interval.

## 4. The moving endpoint

Uniformly for nonempty $`S`$ we have

```math
 |\langle F(t,x+p(t)),f_S\rangle|
 \ll W(B+2)/\sqrt L+W^2 L/r. \qquad\text{(5)}
```

For the smoothed part $`P_L F_t`$ this follows from (2) by spatial integration by parts because $`f_S`$ has a periodic spatial primitive of sup norm at most $`W`$.

For $`G_t`$ change variables to $`y=x+p(t)`$. Partition time into intervals of length $`h_{\max S}/2`$. On each, $`f_S(t,x)=b(x)`$ is fixed and its periodic primitive $`U`$ is bounded by $`W`$. Write $`v(t)=-p'(t)=q/t^2\asymp r`$. Then almost everywhere on this time interval,

```math
 b(y-p(t))=v(t)^{-1}\frac{d}{dt} U(y-p(t)).
```

Integrate by parts in $`t`$ against $`G_t(y)`$, splitting at every jump of $`G_t`$ and combining the adjacent terms there. The outer boundary terms on each time interval contribute at most $`O(WL/r)`$ after integrating in $`y`$ with measure $`dy/N`$, by (3). There are at most $`16 W`$ intervals. The internal jump terms over all intervals total $`O(WL/r)`$ by (3), and differentiating $`1/v`$ gives the same bound since $`|(1/v)'|\ll 1/r`$. This proves (5).

## 5. A positive test for each sign

For $`\sigma\in\{-1,1\}`$ choose $`\epsilon=1/16`$ and set

```math
 R_\sigma=\prod_{i=0}^{m-1}(1+\sigma\epsilon f_i).
```

This is nonnegative with integral one. Its constant term pairs to zero with $`D`$. All errors in (4) from the replacement and all moving terms (5) in the expanded pairing total in absolute value at most

```math
 O\big((1+\epsilon)^m(W/N+ W(B+2)/\sqrt L + W^2 L/r)\big)=o(1).
```

Here $`B\le \log r`$ and $`(1+\epsilon)^m\ll W^{\log_2(1+\epsilon)}`$. Using (4) and grouping nonsingletons by $`d=\max S-\min S`$ gives

```math
 \sigma\langle D,R_\sigma\rangle
 \ge \frac{m}{128}\left(\frac78\epsilon
       -\epsilon^2\sum_{d\ge1}2^{-d}(1+\epsilon)^{d-1}\right)-o(1)
 \gg \log r.
```

The sum is $`1/(1-\epsilon)`$. Choose $`\sigma=-1`$ in the first case and $`+1`$ in the second. The one-sided bound on $`D`$ gives $`B+2\gg\log r`$, as required.

The [moment extension](moments.md) gives the same order at $`p=\infty`$ and a sharp interpolation down to $`p=1`$, including a direct proof of the upper estimates.

## Prior work and what is new

The result concerns the rate in the first two mean-normalized questions associated with [Erdős Problem 1221](https://www.erdosproblems.com/1221). [Korsky’s Theorem 1.1](https://arxiv.org/pdf/2609.07196v2#page=2) supplies the earlier one-sided $`\sqrt{\log r}`$ lower bounds and the sharp order of the ratio excess. His comparison of nearby times is the starting point. The Riesz product uses the classical planar discrepancy method of Roth, Schmidt and Halász in the form of a Haar product test. [Clément and Steinerberger, Theorems 2–3](https://arxiv.org/pdf/2511.14637#page=2) give the earlier logarithmic upper estimates. The step here is to force order $`\log r`$ **separately in each direction**, rather than only through the ratio, and to identify the matching one-sided moment orders in the [supplement](moments.md). The lower bounds there average over a block of prefix lengths; they cannot hold for every single prefix.

## References

* N. G. de Bruijn and P. Erdős, [Sequences of points on a circle](https://www.renyi.hu/~p_erdos/1949-13.pdf), Proc. Kon. Ned. Akad. Wetensch. 52 (1949), 14–17.
* [CS] F. Clément and S. Steinerberger, [Balanced Stick Breaking](https://arxiv.org/abs/2511.14637).
* [K] S. Korsky, [A Resolution of the de Bruijn–Erdős Consecutive-Gap Problem](https://arxiv.org/abs/2609.07196v2), September 2026.
