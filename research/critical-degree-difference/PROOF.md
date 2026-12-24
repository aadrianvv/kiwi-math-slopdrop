# A degree-difference estimate from a single gap potential

Research draft. Put $n\ge1$, $\delta_n=\sqrt{2(n+2)/(n+1)}$, and
$$
 I_\delta(u)=\iint_{S^n\times S^n}
 \frac{\mathbf1_{\{|u(x)-u(y)|>\delta\}}}{|x-y|^{2n}}\,dx\,dy.
$$
We use round volume and chordal distance. Let $\|\cdot\|_*$ be the BMO **seminorm**, the supremum of the mean absolute oscillation over caps (including the whole sphere). Let $u,v\in\mathrm{VMO}(S^n;S^n)$, $h=u-v$.

**Theorem.** For every $0<\delta<\delta_n$ there are $c,C>0$ depending only on $n,\delta$ such that
$$
 |\deg u-\deg v|\le C\|h\|_*\, I_\delta(u)
 \qquad\text{if }\|h\|_*\le c,\quad I_\delta(u)<\infty.
 \tag{1}
$$
For $p>n$ let $s=n/p$ and $[h]^p=\iint |h(x)-h(y)|^p/|x-y|^{2n}$. Without the smallness condition,
$$
 |\deg u-\deg v|\le C_{n,p,\delta}\left(
 [h]\,I_\delta(u)^{1-1/p}+[h]^p\right)
 \tag{2}
$$
when both quantities on the right are finite. In particular on $W^{n/p,p}(S^n;S^n)$, $p>n$,
$$
 |\deg u-\deg v|\le C_{n,p}[u-v]\,([u]^{p-1}+[v]^{p-1}).
 \tag{3}
$$

This supplies the remaining range in [Brezis–Mironescu–Shafrir, Open Problem 3](https://www.numdam.org/item/10.1051/cocv/2016037.pdf#page=5): the degree is uniformly continuous on bounded sets in the critical norm. Their [Proposition 7.9](https://www.numdam.org/item/10.1051/cocv/2016037.pdf#page=28) covers $p\le n+1$, and [Mironescu–Shafrir](https://cris.technion.ac.il/en/publications/a-uniform-continuity-property-of-the-winding-number-of-self-mappi-2/) already cover the circle for all $p>1$. We distinguish this two-map assertion from the classical single-map degree and gap estimates; see for example [Van Schaftingen on gap potentials and homotopy](https://doi.org/10.1515/anona-2020-0047). No assertion about $\delta=\delta_n$ is made.

## 1. Averaging and the gap test

There are $\eta,\gamma>0$ depending only on $n,\delta$, with $\eta<1/4$, such that any probability $\mu$ on $S^n$ of barycenter of norm $\le 2\eta$ has
$$
 (\mu\times\mu)\{|a-b|>\delta\}\ge\gamma.
 \tag{4}
$$
Otherwise by compactness and lower semicontinuity on the open gap set, a probability of barycenter zero would be supported on a set of diameter at most $\delta$. By Carathéodory, $0=\sum\lambda_i a_i$ for at most $n+2$ support points with nonnegative weights of sum one. Then
$$
 2=\sum_{i,j}\lambda_i\lambda_j|a_i-a_j|^2
 \le\delta^2(1-\textstyle\sum_i\lambda_i^2)
 \le\delta^2(n+1)/(n+2)<2,
$$
a contradiction.

Use smooth positive averaging at scale $t$ for $0<t\le4$: a nonnegative kernel proportional to $\rho(|x-y|^2/t^2)$, normalized to have integral one in $y$, where $\rho$ is smooth, constant positive on $[0,1/3]$ and zero on $[1,\infty)$. Write $U(x,t),V(x,t)$ for the averages of $u,v$. Their top faces at $t=4$ are constant. Choose a smooth radial $\chi$ supported in the open $\eta$-ball of $\mathbb R^{n+1}$ with integral one, and put $\omega=\chi(z)\,dz_1\wedge\cdots\wedge dz_{n+1}$. Orient the cylinder $S^n\times(0,4)$ with the positive source orientation on its lower face. Then
$$
 \deg u-\deg v=\int_{S^n\times(0,4)} (U^*\omega-V^*\omega).
 \tag{5}
$$
Indeed for small $t$ the averages have norm uniformly near one by VMO and their normalizations have the VMO degree (comparison with cap averages uses the same mean oscillation). Integrate from such a $t$ to the top and apply Stokes to a primitive of $\omega$; it is closed outside the $\eta$-ball and integrates to one over the unit sphere. Its pullback on the constant top face vanishes.

For $r=4\cdot 2^{-k}$, $k\ge0$, cover $r/2\le t\le r$ by boxes with base caps of radius $r$ from a separated $r$-net. Use disjoint measurable pieces subordinate to this cover when integrating. Write $B$ for the cap of radius $3r$ about the base center, taking the full sphere when appropriate, and
$$
 e_B=\fint_B |h-h_B|,\qquad h_B=\fint_B h .
$$
The enlarged caps have bounded overlap at each scale and volume comparable to $r^n$ up to constants depending only on $n$. On each box,
$$
 r(|DU|+|DV|)\le C,\quad
 r|D(U-V)|\le C e_B,\quad
 \big||U|^2-|V|^2\big|\le C e_B.
 \tag{6}
$$
The derivative estimates follow by differentiating the kernel in position and scale: it has size $O(r^{-n})$, derivatives $O(r^{-n-1})$, support in $B$, and the derivatives annihilate constants. The last estimate follows by subtracting the two variance identities: $1-|U|^2$ is half the weighted pairwise mean of $|u(y)-u(z)|^2$, and the difference from the analogous expression for $v$ costs at most twice the weighted mean of $|h(y)-h(z)|$.

## 2. Summation

Call a box active if either pullback in (5) is nonzero somewhere on it. By radiality, $\chi$ is Lipschitz as a function of squared radius on the unit ball. Hence (6) and multilinearity bound the absolute integral of the **difference** over any part of this box by $C e_B$: the density is $O(r^{-n-1}e_B)$ and the volume is $O(r^{n+1})$.

If $e_B\le c$ for a sufficiently small fixed $c$, activity forces $|U|\le2\eta$ somewhere on the box by (6). Apply (4) to the weighted law of $u$ at that point. Since the weights are bounded by $C r^{-n}$, the pairs in $B^2$ with value gap $>\delta$ have product volume at least $c' r^{2n}$. Thus
$$
 \#\{\text{active boxes with }e_B\le c\}\le C I_\delta(u).
 \tag{7}
$$
Indeed multiply their pair volumes by $r^{-2n}$ and sum: for each pair $y,z$ the possible scales satisfy $r\ge |y-z|/6$, with bounded overlap at each scale, so their weights sum to at most $C |y-z|^{-2n}$. When $\|h\|_*\le c$ all boxes satisfy this oscillation bound and (1) follows.

Also, by Jensen and the same geometric summation,
$$
 \sum_{\text{all boxes}}e_B^p
 \le C\sum_B r^{-2n}\iint_{B^2}|h(y)-h(z)|^p\,dy\,dz
 \le C[h]^p.
$$
Apply Hölder to the boxes counted in (7), and $e_B\le c^{1-p}e_B^p$ to the others. This proves (2). Finally $I_\delta(u)\le\delta^{-p}[u]^p$, and $[h]\le[u]+[v]$, giving (3). $\square$
