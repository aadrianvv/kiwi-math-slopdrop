# A uniform approximation within one logarithm of the answer

For the [Erdős–Straus prime-support problem](../../p16a-prime-supports.md), suppose $\pi(n)<k=\pi(n)+t=o(n)$. Let $L=\log n$, $J=\log L$, $U=\log(n/t)$ and use the explicit piecewise function $B$ of the main proof. Define
$$
 v=\min\{1,\log_n(tL)\},\qquad D=L B(v),\qquad
 Q=\max\left\{J,\frac{U}{\log(2+U/J)},\frac{e^D}{1+D}\right\},
 \qquad z=\frac{t}{\pi(n^{1/3})}.
$$
With absolute implied constants,
$$
 \boxed{Q\ll f(k,n)\ll Q\min\{\log Q,\log(2+z)\}.}
 \tag{1}
$$
In particular $\log f=\log Q+O(\log\log Q)$ throughout. For $U\le\sqrt{LJ}$ we also have $f\asymp Q$. The [dense](dense.md), [quantile](quantile.md), [transition](alteration.md) and [small-excess](sharp.md) results give equivalents for $f$ in the ranges stated there. The bounds (1) leave the general equivalent open.

## Proof

It suffices to show the ratios in (1) are bounded along a further subsequence of every sequence, since a failure of a uniform bound would give a sequence along which the ratio tends to infinity. In particular any dependence on a fixed positive distance from a limiting endpoint is harmless in the individual cases below. Pass to a subsequence on which $U/L$ has a limit. Note that $\log Q=O(L)$ since $D\le L/2$. Consequently for $v\ge7/15$ we have $\log(2+z)\gg L\gg\log Q$, by the prime number theorem.

### Positive limit of $U/L$

In this case $v$ stays bounded away from $1$. Therefore $D\asymp L$ and $Q\asymp e^D/L$. Write $S=\pi(\sqrt n)$.

For $v\le 7/15$, $D=L/2$ if $v\le1/3$ and $D=L/2-(9/4)(v-1/3)L$ otherwise. Since $tL/n^{1/3}\sim3z$,
$$
 Q\asymp S(1+z)^{-9/4}.
$$
If $z$ stays bounded, use [the bounded-ratio lower bound](threshold.md) and the classical upper bound $2S+1$. If $z\to\infty$ then $v\le7/15$ gives $z\le n^{2/15}$ eventually. The [crossover theorem](crossover.md) gives
$$
 S z^{-9/4}\ll f\ll S z^{-9/4}\log z ,
$$
which suffices as $\log z=O(L)$ and $\log Q\asymp L$. For $v\ge7/15$ the [later polynomial ranges](later-scales.md) give exactly $e^D/L\ll f\ll e^D$.

### Zero limit of $U/L$

Here $v\to1$. When $v=1$ we have $D=0$, and otherwise
$$
 D=\max_{r\ge3,\ r\in\mathbb Z}\frac{U-J-L/r}{r-2}.
$$
For $D\ge D_0=(J+\log J)/2$, the [tilted bound](tilted.md) gives $e^D/D\ll f\ll e^D$. We have $U\asymp\sqrt{LD}$, and $U/\log(2+U/J)\ll\sqrt{LD}/J$ since $D\ge J/2$. Uniformly for $D\ge D_0$,
$$
 \frac{\sqrt{LD}}{J}\ll \frac{e^D}{D}.
$$
Indeed $D^{3/2}e^{-D}$ decreases there and $e^{D_0}=\sqrt{LJ}$. Hence $Q\asymp e^D/D$, with $\log Q\asymp D$, as required.

In the rest $D<D_0$, so $U=O(\sqrt{LJ})$. Otherwise along a subsequence with $U/\sqrt{LJ}\to\infty$, testing an integer near $2L/U$ gives $D\gg U^2/L\gg J$ with diverging ratio. Also $e^D/(1+D)\ll\sqrt{L/J}$ by monotonicity.

First take $U=o(\sqrt{LJ})$. We have $D=O(U^2/L)$ since any positive numerator requires $r>L/U\to\infty$ and $U/r-L/r^2\le U^2/(4L)$. For $U\le L^{1/3}$ this gives $D=o(1)$ and for larger $U$ it gives $e^D=L^{o(1)}=o(U/J)$. Thus $Q\asymp\max\{J,U/\log(2+U/J)\}$. If $U/J$ stays bounded, the [quantile bound](quantile.md) gives $f\asymp J$. If $U/J\to\infty$, use [the dense equivalent](dense.md) and $\log U\ge\log(U/J)$ to get $f\asymp U/\log(U/J)$.

Finally take $U\asymp\sqrt{LJ}$. Here $Q\asymp\sqrt{L/J}$. The second construction in [the dense proof](dense.md) applies since $J=o(U)$ and $U=o(L)$, giving $f\gg U/\log U\asymp Q$. For the upper bound we have
$$
 D=U^2/(4L)+o(1).
$$
Indeed $r>L/U$ in the maximum gives the upper estimate with an error $O(U^3/L^2)$, and rounding $2L/U$ gives the lower estimate with error $O(U^3/L^2+JU/L)=o(1)$. Choose $t'=\lfloor n\exp(-2\sqrt{L(D_0+1)})\rfloor$. We have $1\le t'\le t$ eventually since $D<D_0$. The corresponding $D'$ is $D_0+1+o(1)$. Monotonicity in $k$ and the tilted bound give
$$
 f(\pi(n)+t,n)\le f(\pi(n)+t',n)\ll e^{D'}\ll\sqrt{LJ}\asymp Q\log Q.
$$
This argument includes the boundary where the upper estimate of [the critical window](alteration.md) no longer applies. If $U\le\sqrt{LJ}$, pass to a subsequence with $U/\sqrt{LJ}\to c\in(0,1]$ in this last case. The [transition equivalent](alteration.md) gives $f\asymp Q$. The preceding $U=o(\sqrt{LJ})$ case proves the same assertion when the limit is zero.

See [the inner-window estimates](window.md) for the residual gap and the [restricted-reservoir theorem](reservoir-obstruction.md) for a limitation on one way of closing it. The latter does not determine the unrestricted constant.
