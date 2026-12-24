# A lower bound for the one-dimensional star discrepancy constant

Let $D_n(x)=\#\{i\le n:x_i<x\}-nx$ for a sequence in $[0,1)$, and define
$$
 c^*=\inf_{(x_i)}\limsup_{n\to\infty}
 \frac{\sup_x|D_n(x)|}{\log n}
$$
using natural logarithms. We propose
$$
 c^*>0.06659 .
$$
This addresses [G. Larcher (2014), Open Problem 16](https://arxiv.org/abs/1407.2380), improving the lower bound $0.065664679\ldots$ of [Larcher and Puchhammer (2016)](https://doi.org/10.1515/udt-2016-0001). We use the same recursive split and the difference of the two maximum envelopes. Our estimate uses a potential that keeps track of the winning indices. We exploit the index constraint on both outer parts of the split and compensate for interruptions from adjacent jumps.

## 1. A split

For large $N$ put $m=\lfloor 50N/173\rfloor$, $k=N/m-2=73/50+o(1)$. Split $\{1,\ldots,N\}$ into early indices $1,\ldots,m$, middle indices $m+1,\ldots,N-m$, and late indices $N-m+1,\ldots,N$. Put
$$
 f(t)=\max_{n\text{ late}}D_n(t/m)-\max_{n\text{ early}}D_n(t/m),\qquad 0\le t\le m .
$$
We can suppose the $x_j$ are distinct and interior, by perturbation and dominated convergence for the integral of $|f|$.

Call $t=mx_j$ an event. Between events the two maximizing indices $n_2,n_0$ are piecewise constant, each nonincreasing because larger indices give steeper lines. Define
$$
 p=(m-n_0)/m,\qquad q=(n_2-N+m)/m .
$$
Thus $p,q\in[0,1]$, $p$ is nondecreasing and $q$ nonincreasing between events, and $f'=-(k+p+q)$ there except at finitely many switches. At a middle event $f$ jumps up by one and neither maximizing index changes, apart from possible ties. At every other event it jumps up by an amount in $[0,1]$ since an early event adds one to every late score and a late event leaves every early score unchanged. At all events use the one-sided limits of both the values and the winners. At a middle event a switch from a tie has the same direction as a switch between events.

## 2. A potential

Write $\lambda=93/500$, $b_z=\lambda^2/(2(k+z))$ for $0\le z\le1$, and $y_+=\max(y,0)$. For $u\ge0$ put
$$
 G_p(u)=\min_{p\le z\le1}\left\{
 \frac{(\lambda-u)_+^2-\lambda^2}{2(k+z)}
 +\frac{(u-\lambda)_+^2}{2(k+z+1)}\right\}.
$$
In particular $G_p(0)=0$, $G_p(u)\ge-b_0$, and $G_p$ increases weakly with its subscript. Along the path let
$$
 P(t)=\begin{cases}
 G_p(f(t)),& f(t)\ge0,\\
 -G_q(-f(t)),& f(t)<0.
 \end{cases}
$$
On each event-free interval the measure
$$
 dR=(|f(t)|-\lambda)\,dt+dP(t)
$$
is nonnegative. Indeed winner switches can only increase $P$. For $u<\lambda$ the minimizing $z$ is $p$, so $\partial_uG_p(u)=(u-\lambda)/(k+p)$. For $u>\lambda$ the derivative wherever it exists is at most $(u-\lambda)/(k+p+1)$ by using a minimizer at $u$ as a competitor just to its right. The functions are locally Lipschitz. Thus $\partial_uG_p(u)\le(u-\lambda)/(k+p+q)$, with the analogous inequality interchanging $p,q$. Multiplication by $f'$ proves the assertion, including on the negative part by the sign convention.

Since $P$ vanishes at both endpoints, writing $\Delta P_j$ for its change at event $j$ gives
$$
 \int_0^m (|f|-\lambda)\,dt
 =\sum_j\Delta P_j+R, \tag{1}
$$
where $R$ is the total nonnegative measure on the event-free intervals.

## 3. Event charges

An event is crossing if $f^-\le0\le f^+$, including equality. Assign each middle event the lower bound
$$
 A=\min_{z,w\in\{0,1\}}\left(
 -b_z-b_w+\frac{(1-2\lambda)^2}{2(2k+z+w+2)}
 \right).
$$
Assign each outer event the lower bound $-b_0-b_\alpha$, where
$$
 \alpha=(j-N+m)/m\quad\text{for late }j,\qquad
 \alpha=(m-j)/m\quad\text{for early }j.
$$
We show that the right side of (1) is at least the sum of the assigned bounds.

**Middle crossings.** Write $u=-f^-$ and $v=f^+$, so $u+v=1$. The change $G_{q^-}(u)+G_{p^+}(v)$ is at least $A$ by dropping the positive terms $(\lambda-u)_+^2,(\lambda-v)_+^2$ in the two minima and applying Cauchy–Schwarz to the two remaining positive terms, since $(u-\lambda)_++(v-\lambda)_+\ge1-2\lambda$. This gives the expression defining $A$ with $z,w\in[0,1]$. Its minimum is at a corner. For fixed $w$ the derivative in $z$ has the sign of
$$
 \lambda/(k+z)-(1-2\lambda)/(2k+z+w+2),
$$
which can only change from positive to negative by clearing denominators. The same holds for $w$.

**Noncrossings.** Each has surplus at least $b_1$ over its assignment, for $k$ sufficiently close to $73/50$. For a positive noncrossing write $0<u=f^-\le f^+=v$. For an outer event $G_{p^+}(v)-G_{p^-}(u)\ge-b_0$. When $u\le\lambda$ use $G_{p^-}(u)\le0$, and otherwise the quadratic term for $v$ is at least $(u-\lambda)^2/(2(k+2))$, while $G_{p^-}(u)\le G_1(u)$. For a middle event $v=u+1$, giving instead
$$
 G_{p^+}(v)-G_{p^-}(u)\ge -b_0+
 \frac{(1-\lambda)^2}{2(k+2)} > A+b_1
$$
by the same argument, using $(u+1-\lambda)^2-(u-\lambda)_+^2\ge(1-\lambda)^2$. The strict inequality holds at $k=73/50$ and hence nearby. Negative noncrossings satisfy the identical estimates with $u=-f^+$, $v=-f^-$ and the $q$ subscripts exchanged.

**Late crossings.** The incoming part $G_{q^-}(-f^-)$ is at least $-b_0$. To budget the outgoing part $G_{p^+}(f^+)$ at $-b_\alpha$, first suppose $f$ reaches zero before or at the left limit of the next event, or at the right boundary of the domain. Until it does, the winning late index must be $\ge j$. Indeed a candidate $n<j$ did not jump at this event. Compared with the early winner just before the event it starts at a difference at most $f^-\le0$, which decreases strictly until the next event. So throughout the positive segment $q\ge\alpha$ and $-f'\ge k+\alpha$. Adding the portion of $R$ on this segment to the outgoing part cancels that potential and gives exactly the integral of $|f|-\lambda$ there. It is at least
$$
 -\int_0^\lambda\frac{\lambda-u}{k+\alpha}\,du=-b_\alpha.
$$
If the outgoing value is zero the same estimate is immediate.

If the next event interrupts the segment while $f$ is still positive, it is necessarily a positive noncrossing. Since $G_{p^+}(f^+)\ge-b_0$, the shortfall is at most $b_0-b_\alpha\le b_0-b_1\le b_1$. Use that next event's surplus.

**Early crossings.** Now treat the outgoing part at $-b_0$ and the incoming part at $-b_\alpha$. On the immediately preceding negative segment the winning early index must be $<j$. Otherwise a candidate $n_0\ge j$ winning there and any late candidate both gain one at the event. The difference of the latter from this early candidate starts negative, decreases strictly and does not jump there, contradicting $f^+\ge0$. Thus $p\ge\alpha$ on that negative segment. Integrate back to the last zero, using $(|f|-\lambda)\,dt+dP$ as before, or charge a shortfall of at most $b_1$ to the previous negative noncrossing if interrupted.

The segments used for $R$ are disjoint up to endpoints because $f$ decreases strictly between events and the two uses require opposite signs. Any positive noncrossing can be charged only by the immediately preceding event and any negative one only by the immediately following event. This proves the claimed total charge bound.

## 4. Recursion

Dividing (1) by $m$ and taking the Riemann sums over both sets of outer indices gives
$$
 \int_0^1 |f(mx)|\,dx\ge
 C-o(1),\qquad
 C=\lambda+\tfrac{73}{50} A(73/50)-\lambda^2\left(\tfrac{50}{73}+\log(123/73)\right).
$$
Here $A(73/50)=0.014429806936\ldots$ denotes the value at $k=73/50$. The error is uniform over all configurations. The same bound holds for the difference of the two minimum envelopes by reflection in $1/2$.

Let $T(N)$ be the infimum over configurations of the integral of the range $\max_{n\le N}D_n-\min_{n\le N}D_n$ using indices starting at one. Taking only the two outer blocks and expressing the maximum and minimum of two numbers by their half-sum and absolute difference gives
$$
 T(N)\ge T(\lfloor50N/173\rfloor)+ C-o(1).
$$
Indeed, the range in the late block is unaffected by subtracting the common prefix discrepancy, and each outer block has length $m$. Iteration down to any fixed sufficiently large threshold gives $\liminf T(N)/\log N\ge C/\log(173/50)$. The range is at most twice the largest absolute discrepancy of any prefix. Therefore
$$
 c^*\ge \frac{C}{2\log(173/50)}>0.06659,
$$
where $C=0.16532203258\ldots$. For example, the last strict inequality also follows using the upper bounds $\log(123/73)<0.521725$ and $\log(173/50)<1.241269$, obtained from $\log x=2\sum_{j\ge0}((x-1)/(x+1))^{2j+1}/(2j+1)$ with a geometric tail estimate.

See the [rational check](check.py) for the numerical inequalities and the [source notes](sources.md) for prior bounds and search limits.
