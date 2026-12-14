# Infinite conditional endpoint rank in the stationary left Hammersley process

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

The main result here is the infinite-rank statement in Theorem 2, excluding every finite spatial Markov order. The finite stationary density in Theorem 1 follows from the 2001 determinant of Levikson, Rolski and Weiss as detailed below; the stationary-law formula is **not** claimed as new.

## 1. Statement

Let $0<X_1<\cdots<X_k$ drift with $\dot X_i=X_i$. At each atom $(u,t)$ of a rate-one space-time Poisson process on $(0,\infty)^2$, move the first particle to the right of $u$ to $u$, if there is such a particle. This is the finite-particle process in [Aldous's stationary-law problem](https://www.stat.berkeley.edu/~aldous/Research/OP/left_Hamm.html), going back to [Aldous and Diaconis, 1993, §§4.1–4.2](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf) and mentioned in [their 1999 survey, §5.2](https://www.stat.berkeley.edu/~aldous/Papers/me86.pdf).

For any integer $\ell$ define the entire function
$$
 F_\ell(t)=\sum_{r\ge0}\frac{t^r}{r!(r+\ell)!},
$$
where a reciprocal negative factorial means zero. For $t>0$ this is $t^{-\ell/2}I_{\ell}(2\sqrt t)$ with the modified Bessel function. Write
$$
 W_k=\{x:0<x_1<\cdots<x_k\}.
$$

**Theorem 1 (earlier determinant, stationary-density form).** The unique stationary probability on $W_k$ has the strictly positive density
$$
 \boxed{\displaystyle
 f_k(x)=e^{-x_k}\det\big[F_{1-i+j}(x_k-x_i)\big]_{i,j=1}^k .}
 \tag{1}
$$
In particular this is a single determinant of order $k$, not a sum over partitions or a multi-time Fredholm determinant. The laws are consistent in $k$. The first position is exponential of rate one and is independent of all consecutive gaps under these laws.

**Theorem 2 (particle index).** Under the consistent law, the sequence of positions is not Markov of any finite order, even allowing index-dependent transitions. More strongly, for every $k\ge3$, fixing any interior positions $0<x_2<\cdots<x_{k-1}$, the endpoint kernel
$$
 (x,y)\longmapsto f_k(x,x_2,\ldots,x_{k-1},y),
 \qquad 0<x<x_2,\quad y>x_{k-1},
$$
has infinite rank, even modulo almost-everywhere equality. This concerns the index at a fixed time, not the Markov property in physical time. The [1993 notes remark after (48), p. 39](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf#page=39) that the order-one property appears false.

The setting has standard connections with Poissonized Robinson–Schensted and nonintersecting paths. See [Borodin and Olshanski](https://arxiv.org/abs/math-ph/0402064) for dynamical Plancherel correlations, [Nica](https://arxiv.org/abs/1404.4015) for decorated tableaux and Poisson walkers, and [Marciniak, Maślanka and Śniady](https://arxiv.org/abs/2005.13824) for asymptotic Poisson laws. We verify the fixed-$k$ stationary density directly, without any integrable-process theorem. We do not claim newness for the general representations, the one-point Toeplitz determinant, or existence and uniqueness.

### Relation to the earlier Bessel determinant

The stationary density is an elementary consequence of [Levikson, Rolski and Weiss, *Layering of the Poisson process in the quadrant*, (2.4), p. 423](https://www.math.uni.wroc.pl/~pms/files/21.2/Article/21.2.11.pdf#page=7) and [Theorem 2.5, (2.10)–(2.13), p. 425](https://www.math.uni.wroc.pl/~pms/files/21.2/Article/21.2.11.pdf#page=9). Their formula is for the probability of no last-particle jump starting at specified positions. Here are the conversion and normalization; §§2–3 alternatively verify (1) directly.

Use unit space-time Poisson input on the positive quadrant, without drift, from an initially empty list. At time $t>0$, the $i$th position $P_i(t)$ is the smallest last label of an increasing chain of length $i$. This follows by the first-larger-top update, and these minima exist almost surely: split $(0,t)$ into $i$ ordered subintervals and wait along the label axis for successive points in them. The process $e^s P_i(e^s)$ for the first $k$ positions is stationary by area-preserving scaling of the quadrant and has the indicated drift and jump intensity. Thus at $s=0$ its stationary law is that of $(P_i(1))_{i=1}^k$.

For $0=x_0<x_1<\cdots<x_k$, reflect the Poisson rectangle $[0,x_k]\times[0,1]$ by $(u,t)\mapsto(x_k-u,1-t)$. The event that $P_i(1)>x_i$ for all $i$ excludes, for each $i$, an increasing chain of length $i$ below label $x_i$. After the reflection, reversing the chain, this excludes an increasing chain of length $i$ above $y_{k-i}$ where $y_r=x_k-x_{k-r}$. Boundary coincidences have probability zero. Start the no-drift process instead with the ordered list $y_1,\ldots,y_k$. A jump of particle $k$ by time one is equivalent to the existence of one of these excluded chains: the starting list acts as an increasing prefixed word. A chain of length $i$ can extend its first $k-i$ letters, and any length-$k$ chain ending below $y_k$ that uses $k-i$ initial letters has its last $i$ entries above $y_{k-i}$. This includes $i=k$, where $y_0=0$. Marks above $y_k$ have no effect on this event.

The cited formula at time one now gives
$$
 \Pr(P_i(1)>x_i\ \forall i)=e^{-x_k}H_{k-1}(y_1,\ldots,y_{k-1})
 =e^{-x_k}\det[F_{j-i}(x_k-x_i)]_{i,j=1}^{k-1}.
$$
Indeed their $\iota_\theta$ is $F_{-\theta}$; transpose the matrix in (2.13) and reverse both orders. The empty determinant is one. Applying $-\partial_{x_i}$ for $i<k$ shifts the index in each row up by one because $F_\ell'=F_{\ell+1}$, including at zero. The last $-\partial_{x_k}$ takes this determinant minus its derivative, with common factor $e^{-x_k}$. In the derivative only the last column shift survives. This is precisely expansion of (1) along the bottom row $(0,\ldots,0,1,1)$ when $k\ge2$, and gives $e^{-x_1}$ directly when $k=1$. All positions are strictly ordered almost surely, so no boundary law is omitted.

## 2. Positivity and normalization

Put $R_i(t)=(F_{1-i+j}(t))_{j=1}^k$, also allowing $i$ outside $1,\ldots,k$. Write $D$ for the determinant in (1), with $t_i=x_k-x_i$. We use
$$
 R_i'=R_{i-1},\qquad
 tF_\ell'=F_{\ell-1}-\ell F_\ell .
 \tag{2}
$$
Both follow coefficientwise, including at zero and for negative indices. Every fixed $F_\ell(t)$ on $t\ge0$ grows at most polynomially times $\exp(2\sqrt t)$: for $\ell\ge0$ compare with $F_0(t)\le(\sum_r t^{r/2}/r!)^2$, and use $F_{-j}(t)=t^jF_j(t)$ for $j>0$.

For positivity use the following path integral. A path from start $i$ begins at level $1-i$ at time $x_i$, makes unit upward jumps until time $x_k$, and then makes unit downward jumps until time $x_k+1$. Integrate over ordered jump times with Lebesgue measure, giving mass one to no jumps. To end at level $-j$, a path with $r$ upward jumps needs $r+1-i+j$ downward jumps. The resulting total weight is precisely $F_{1-i+j}(t_i)$. Thus the determinant expands as a signed integral over path families with permuted endpoints. Absolute convergence follows from the individual path sums. A first collision cancels by exchanging the two tails from that time; simultaneous jumps or a jump exactly at a start or switching time have measure zero. On each fixed interleaving of jump times the exchange just reassigns the same times, so it preserves the measure and reverses the endpoint sign. A newly started path begins strictly below all earlier paths, since their levels have not yet decreased. Without collisions the paths therefore end in the original order. There is positive volume of such families: take no upward jumps, then one downward jump per path, in the order $k,k-1,\ldots,1$. In particular $D>0$.

Here is an exact normalization check for all $k$. Fix $y=x_k$ and integrate over $y>t_1>\cdots>t_{k-1}>0$. Integration of row 1 in $t_1$ replaces it by $R_2(y)-R_2(t_2)$, whose second term duplicates the next row. Continue successively, obtaining rows $R_2(y),\ldots,R_k(y),R_k(0)$. For $k\ge2$ the last row is $(0,\ldots,0,1,1)$. Write
$$
 G_m(y)=\det[F_{j-i}(y)]_{1\le i,j\le m},\qquad G_0=1 .
$$
Expanding the last row gives marginal density $e^{-y}(G_{k-1}-G'_{k-1})(y)$: indeed, differentiating $G_{k-1}$ shifts one column to its successor, leaving only the last-column derivative. This formula holds also for $k=1$. The density integrates to one since $G_m(0)=1$ by triangularity and $e^{-y}G_m(y)\to0$ by the growth bound. Changing variables to $x_1$ and the successive gaps in (1) now proves the stated independence.

For example, writing arguments explicitly, the two smallest nontrivial cases are
$$
 f_2=e^{-x_2}(F_1-F_2)(x_2-x_1)
$$
and, for $a=x_3-x_1$, $b=x_3-x_2$,
$$
 f_3=e^{-x_3}\big[F_1(a)(F_1-F_2)(b)-(F_2-F_3)(a)F_0(b)\big].
$$
The former agrees with (46)–(48) of the 1993 notes. The preceding marginal check uses $G_1=F_0$ and $G_2=F_0^2-yF_1^2$ in these cases.

## 3. Direct balance and stationarity

For densities on $W_k$ let
$$
 (Kg)(x)=\sum_{i=1}^{k}\int_{x_i}^{x_{i+1}}
 g(x_1,\ldots,x_{i-1},z,x_{i+1},\ldots,x_k)\,dz,
 \qquad x_{k+1}=\infty .
$$
The total relevant jump rate is $x_k$ and $K$ is the inflow operator since the jump intensity in the destination coordinate is Lebesgue measure. The forward balance identity is
$$
 \sum_i\partial_{x_i}(x_i f)+x_k f=Kf .
 \tag{3}
$$

For $f=e^{-x_k}D$, the left side of (3) after removing $e^{-x_k}$ is $kD+\sum_i t_i\partial_{t_i}D$ by simultaneous dilation of all $x_i$. Let $D_i$ replace row $i$ in $D$ by $R_{i+1}(t_i)$. By (2) this last expression is $\sum_i D_i$: the correction with coefficient $1-i+j$ amounts to $kD$ by multilinearity, since its row and column parts sum to $\sum_i(1-i)+\sum_j j=k$. For $i<k$ the integral in $Kf$ is exactly $e^{-x_k}D_i$, by integrating $R_i$ and dropping the duplicate row at the upper endpoint.

For the last integral keep $x_1,\ldots,x_{k-1}$ fixed, write $y=x_k$, and denote the last-row replacement by $D_k(y)$. Its last row is $R_{k+1}(0)=(0,\ldots,0,1)$. We claim
$$
 D_k'(y)=D_k(y)-D(y).
 \tag{4}
$$
If the last row's argument also increased at speed one, differentiating the determinant would shift columns, with only the final column contributing. The shifted last column still has last entry $F_1(0)=1$; expansion along the last row therefore gives exactly $D_k(y)$. The extra derivative we included for the last row itself is $R_k(0)$, contributing $D(y)$. This proves (4), also for $k=1$. By the subexponential growth bound,
$$
 \int_{x_k}^{\infty} e^{-y}D(y)\,dy=e^{-x_k}D_k(x_k).
$$
This completes (3).

To see why the formal balance suffices, write the density transport for motion without any jumps for duration $s$ as
$$
 U_s g(x)=e^{-ks-(1-e^{-s})x_k}\,g(e^{-s}x).
$$
The factors are the drift Jacobian and the probability of no relevant jump along that trajectory. Differentiating $U_s f$ using (3) gives
$$
 f=U_t f+\int_0^t U_s K f\,ds .
$$
All terms are nonnegative. Iteration bounds from above the sum of the densities of trajectories starting from $f$ with at most any fixed number of jumps, by decomposition at the last jump. The process cannot explode: up to time $t$ all relevant atoms lie in the rectangle with spatial bound $e^t X_k(0)$, finite almost surely. Hence the increasing sum has mass one in the limit and, being bounded above by a density of mass one, equals $f$ almost everywhere. This proves stationarity.

For uniqueness couple two finite initial configurations by the same atoms, and use coordinates $e^{-t}X_i(t)$. They are constant between jumps. Below any positive level smaller than both initial minima, these coordinates initially have no points. Their list there evolves autonomously by the same replacement rule, appending an atom if all current points there lie to its left and fewer than $k$ points are present. The two restricted lists thus agree. Almost surely there is eventually a sequence of $k$ strictly increasing atom positions below that level in increasing time order: the rescaled intensity is $e^t\,du\,dt$, so use $k$ successive disjoint spatial intervals from left to right and wait for an atom in each. After the $j$th selected atom the restricted list has at least $j$ positions at most that atom's position, by induction, since earlier positions can only decrease. Therefore both entire configurations eventually agree. This coupling also works for random starting laws independent of future atoms and proves uniqueness. Projection onto the first $k$ particles preserves the evolution, so uniqueness gives consistency.

## 4. Infinite conditional endpoint rank

Fix $k\ge3$ and the interior positions from Theorem 2. For each fixed $y>x_{k-1}$ the expansion of (1) along its first row expresses the section, in the variable $t=-x$, as
$$
 \sum_{j=1}^k b_j(y)F_j(t+y).
$$
Let $B_y(z)=\sum_j b_j(y)z^j$. This polynomial is nonzero by positivity. We show that the sections belonging to **any** distinct $y_1,\ldots,y_m$ are linearly independent on every open subinterval of $(-x_2,0)$.

Indeed, a vanishing combination with coefficients $c_\ell$ is an entire identity in $t$. Form
$$
 \sum_{\ell=1}^m c_\ell e^{y_\ell z} B_{y_\ell}(z)
 =\sum_{r\ge0}a_r z^r .
$$
By (2) and the series for $F$, the $n$th derivative of the vanishing combination at $t=0$ says exactly $\sum_{r\ge0}a_r/(n+r)!=0$. If $r_0$ is the first nonzero coefficient, multiply by $(n+r_0)!$ and let $n\to\infty$. The remaining tail tends to zero by $\sum_r|a_r|<\infty$, a contradiction. Thus the exponential polynomial vanishes identically. Dividing by the largest exponential and sending $z\to+\infty$ forces its polynomial coefficient to vanish; continuing gives every $c_\ell=0$.

An almost-everywhere finite-rank factorization would, by Fubini, put arbitrarily many such sections in one finite-dimensional space modulo null sets. Their analytic independence rules this out. A Markov property of order $m\ge1$ would make $X_1$ and $X_{m+2}$ conditionally independent given $X_2,\ldots,X_{m+1}$, yielding a rank-one kernel for almost every such interior. This contradicts the preceding argument with $k=m+2$. Independence (order zero) is excluded as well.


## Finite cross-check

[`python check.py`](check.py) independently compares small exact determinant coefficients with brute permutation enumeration through size eight. The proofs above do not depend on these checks.
