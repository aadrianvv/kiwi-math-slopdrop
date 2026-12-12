# A single switch at the irrational transition

Use the notation of [the affine case](../../p6c-fishburn-trotter.md) and [the uniform result](linear.md). Fix $r\ge2$ and let $N=n-r$, $D=r-m/N$. Near the unique interior transition $D_*$ of the two limiting coefficients, the two patterns exchange optimality exactly once as $m$ increases. The concentrated pattern wins on the left and the balanced one on the right, with at most one tied integer. The switch is at
$$
                   m=(r-D_*)N+O_r(1).
$$
Here “near” means on some fixed open interval for $D$ about $D_*$, for all sufficiently large $N$. The two patterns coincide at $m=rN-1,rN$, outside this interval.

Indeed the ratio
$$
 \frac{F_r-1}{F_1-1}=(1-D)\sum_{j=1}^r (1-D/r)^{-j}
$$
decreases from $r$ to zero with strictly negative derivative for $0<D<1$. Every summand including the factor $1-D$ has logarithmic derivative $-1/(1-D)+j/(r-D)<0$. Thus $D_*$ exists and the crossing is simple. Irrationality is proved in the affine case.

Set $\ell=m-(r-1)N$ and $m=rd+b$, $0\le b<r$. The two normalized exact counts are
$$
 W_1=\frac{(N+1)/(\ell+1)+r-1}{r\binom{N+r}{r}},
 \qquad W_{\rm bal}=\frac{(b+1)d+r+1}{(b+1)(d+r+1)\binom{d+r}r}.
$$
For the first, if all $r-1$ full centers precede the remaining center, order them first and then take any order of the remaining $N+1$ points respecting its $\ell$ comparisons. Otherwise all centers precede all leaves and the weak center has $r-1$ possible positions. For the second, condition on the $r$ centers preceding the $d$ common leaves, and insert one more leaf after its $b$ specified centers. The mean last position of these $b$ in the center order is $b(r+1)/(b+1)$ by uniform gaps, also valid at $b=0$ with position zero. Other leaves are free.

At $m\mapsto m+1$ the relative decreases $1-W(m+1)/W(m)$ are respectively
$$
 \frac{N+1}{(\ell+2)(N+1+(r-1)(\ell+1))},\qquad
 \frac{r+1}{(b+2)((b+1)d+r+1)}.
$$
This includes $b=r-1$, since using $b=r$ in the count agrees with increasing $d$ by one and setting $b=0$. Thus $W_1/W_{\rm bal}$ decreases strictly on a fixed neighborhood of $D_*$ for large $N$ if
$$
 2(r-D_*)>r(r+1)(1-D_*)(r-(r-1)D_*).
$$
Indeed, multiply both decreases by $N$ and bound the second one using $b\ge0$.

For $D_0=1-3/(5r)$ we have $F_1(D_0)=8/3-1/r$ and, since $D_0\ge7/10$,
$$
 F_r(D_0)\ge\exp(D_0+D_0^2/(2r))
       \ge e(1-71/(200r))>8/3-1/r .
$$
It follows that $D_*>D_0$. For $r\ge3$ the right side of the desired inequality is less than $24(r+1)/25<2(r-1)$, proving it. For $r=2$ cancel $2-D_*$ to obtain $1-D_*<1/3$. Thus the ratio crosses once. The $O_r(1)$ location error follows from the simple crossing and the uniform $O_r(1/N)$ error in the two scaled counts $N^rW/r!$ about their limiting coefficients on this neighborhood. $\square$

[Exact arithmetic checks](switch_check.py) verify 1,044 pairs of count and decrement formulas against the nested integral and 33,739 strict decrement comparisons. These finite checks are supplementary.
