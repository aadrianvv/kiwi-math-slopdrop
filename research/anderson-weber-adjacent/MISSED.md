# No universal strategy for three-location rendezvous with missed meetings

**Proposed proof.** This concerns [Anderson and Weber (1990), §5 conjecture (5), p. 851](https://www.statslab.cam.ac.uk/~rrw1/publications/Anderson%20-%20Weber%201990%20The%20rendezvous%20problem%20on%20discrete%20locations.pdf#page=13) in their [§4.2 model, p. 848](https://www.statslab.cam.ac.uk/~rrw1/publications/Anderson%20-%20Weber%201990%20The%20rendezvous%20problem%20on%20discrete%20locations.pdf#page=10). **Day one is subject to missed meetings too.** In particular a missed visit does not certify distinct first locations. This is not the related conjecture in [Weber, §4, p. 10](https://www.statslab.cam.ac.uk/~rrw1/research/K3%20revised.pdf#page=10) about starting from known distinct homes and allowing overlooking on subsequent moves. The distinction is essential here.

## 1. Statement

Both players independently use the same private randomized strategy on three locations. There is no common labelling or communication before meeting; each may visit any location each day. At each co-location, including on the first visits, a meeting is detected with probability $q$, independently across days and of the players' strategies. If it is not detected there is no signal. Write $T(q)$ for the first detection day. A fixed strategy can be pre-sampled as a private infinite word along the history of no detection.

**Theorem.** No one strategy minimizes $\mathbb E T(q)$ for all $0<q\le1$. In fact every strategy optimal for perfect detection satisfies, uniformly,
$$
 \mathbb E T(q)\ge 3/q-O(\sqrt q)\qquad(q\downarrow0),
 \tag{1}
$$
whereas at $q=3/3^d$ there are symmetric strategies with
$$
 \mathbb E T(q)\le 3/q+\frac4e-\frac{14}9+\frac{2}{9e^3}+o(1)
 \qquad(d\to\infty).
 \tag{2}
$$
The additive constant in (2) is less than $-0.04$, since $e>8/3$. We do not identify the optimum for each $q$.

The perfect-detection optimum is due to [Weber, Theorem 2.1](https://doi.org/10.1287/moor.1110.0528). We use an equality condition in the limiting form of his Fourier certificate. See also [Long's overlooking note](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/overlooking.md) for bounds and two-visit block optimality in the distinct-home setting. The [Cambridge record of Fan's thesis](https://www.repository.cam.ac.uk/handle/1810/252151) does not make its full text available there; no priority comparison to that text is intended.

## 2. What perfect-detection optimality forces

Label physical locations by $\mathbb F_3$ for analysis. Write $X=(X_1,X_2,\ldots)$ for the physical visits of one player, including the effect of an independent uniform private labelling; $Y$ is an independent copy. Their word laws are invariant under all permutations of the physical labels. In particular
$$
 Z_i=X_{i+1}-X_1,\qquad i\ge1,
$$
gives a process $Z$ independent of the uniform home $X_1$, by translation invariance. Let $Z'$ be the counterpart from $Y$. At $q=1$ a first-day failure leaves distinct homes with difference equally likely $1$ or $2$, independent of the two increment words. Thus the expected additional cost conditional on this failure is
$$
 \mathbb E\,C(Z-Z'),\qquad
 C(w)=\sum_{t=0}^\infty\prod_{i=1}^t b(w_i),\qquad b=(1,1,0)
$$
in index order $0,1,2$. Here $Z-Z'$ has the same law as its negative, so we can fix one of the two home differences.

We claim that at any perfect-detection optimum, for each $k\ge2$,
$$
 Z_k\ \text{is uniform given}\ (Z_1,\ldots,Z_{k-2}).                \tag{3}
$$
We give the details because just knowing one particular optimal policy would not suffice.

Take the limiting minorant from [Weber, equation (6), p. 6](https://www.statslab.cam.ac.uk/~rrw1/research/K3%20revised.pdf#page=6), with his parameter tending to 3. Put
$$
 H=\begin{pmatrix}3&3&2\\2&3&2\\1&1&1\end{pmatrix}.
$$
For $w$ with first nonzero symbol at $j$ put
$$
 F(w)=j+\mathbf1_{\{w_j=1\}} H(w_{j+1},w_{j+2});
$$
at the all-zero word take $F=+\infty$. Then $F\le C$, since $H(u,v)\le1+b(u)+b(u)b(v)$. Equivalently, with $w^+$ the tail after the first symbol,
$$
 F(w)=1+\mathbf1_{\{w_1=0\}} F(w^+)+\mathbf1_{\{w_1=1\}} H(w_2,w_3) .
 \tag{4}
$$
Terms with zero indicator are omitted. Under the product uniform measure the first nonzero index has mean $3/2$, and $H$ has mean 2, so $\widehat F(0)=5/2$.

Use $\omega=\exp(2\pi i/3)$ and write $\widehat F(\alpha)$ for the product-uniform integral of $F(w)\omega^{-\alpha\cdot w}$ for a finitely supported frequency $\alpha$. All these coefficients have nonnegative real part. More specifically, take a frequency ending at its last nonzero coordinate. By conjugation we may suppose that final coordinate is 1. For lengths one, two and three, the real parts are respectively
$$
 \frac12,\qquad \frac1{18}(5,0,4),\qquad
 \frac1{54}\begin{pmatrix}5&0&7\\2&0&1\\8&0&0\end{pmatrix},             \tag{5}
$$
indexed by the preceding symbol for length two, or by the first and second symbols as row and column for length three. For longer lengths remove the first coordinate and multiply by $1/3$. To verify (5) use (4): for a nonzero frequency $(a,\beta)$ the coefficient is
$$
 \tfrac13\widehat F(\beta)+\tfrac13\omega^{-a}\widehat H(\beta_1,\beta_2)
                  \mathbf1_{\{\beta_i=0\ \forall i>2\}},
 \qquad
 \widehat H(u,v)=\tfrac19\sum_{i,j=0}^2 H(i,j)\omega^{-ui-vj},
$$
padding by zeros as needed. In particular the real part is strictly positive whenever the next-to-last frequency coordinate is zero.

To justify the use of this certificate for arbitrary word laws, average $F$ over an independent uniform tail beyond position $h$, keeping the first $h$ symbols fixed. In other words put $F_h(w)=\mathbb E_{\rm unif} F(w_1,\ldots,w_h,U_{h+1},\ldots)$. This has exactly the finite Fourier coefficients above through position $h$. For finite expected cost, $Z-Z'$ is not all zero almost surely, and $F_h$ at this difference is bounded by the first nonzero index plus 3, an integrable variable since $C$ dominates that index. Thus
$$
 \mathbb E C(Z-Z')\ \ge\ \lim_{h\to\infty}\mathbb E F_h(Z-Z')
 =\lim_{h\to\infty}
 \sum_{\alpha\in\mathbb F_3^h}
 \Re\widehat F(\alpha)\left|\mathbb E\omega^{\alpha\cdot Z}\right|^2
 \ \ge\ 5/2.                                                       \tag{6}
$$

The value $5/2$ is attained by the initial-home Anderson–Weber policy: in each pair of visits stay home with probability $1/3$, otherwise visit the two other locations in random order. Conditional on distinct homes each block has, in relative labels, the two increments $(U,-U)$ with $U$ uniform. The difference between the players' $U$'s is uniform, independently across blocks, so each block gives a first-step meeting, a second-step meeting, or no meeting with probabilities $1/3$ each. Its mean duration is $5/3$, hence the additional mean is $5/2$. Thus every perfect-detection optimizer attains equality in (6). Every character moment with positive real-part weight must vanish. Taking frequencies with last coordinate at $k$, nonzero there and zero at $k-1$, with arbitrary earlier coordinates, proves (3) by finite Fourier inversion.

## 3. Rare detection under a perfect-detection optimizer

For $t\ge3$, (3) and independence of $Z$ from the home show that $X_t$ is uniform given the first $t-2$ physical visits. In particular the even subsequence and the odd subsequence are each iid uniform, without any assumption of independence between these subsequences. This also holds for $Y$. Consequently the indicators $I_t=\mathbf1_{\{X_t=Y_t\}}$ are iid Bernoulli of mean $1/3$ within each parity. Moreover for all distinct $s,t$,
$$
 \mathbb E I_s I_t=\sum_{u,v}\Pr(X_s=u,X_t=v)^2\ge 1/9.
$$
For $N_t=\sum_{j=1}^t I_j$ it follows that
$$
 \mathbb E N_t=t/3,\qquad \operatorname{Var}N_t\ge 2t/9,\qquad
 \mathbb E|N_t-t/3|^3=O(t^{3/2}).
$$
For the last bound split by parity; each centered partial sum has fourth moment $O(t^2)$ by independence within that parity. All constants are absolute.

Write $x=-\log(1-q)$. The cubic Taylor polynomial at zero is a lower bound for the exponential on the entire real line, so
$$
 \Pr(T(q)>t)=\mathbb E e^{-x N_t}
 \ge e^{-xt/3}\left(1+\frac{x^2 t}{9}-O(x^3 t^{3/2})\right).
$$
Summing over $t\ge0$ gives
$$
 \mathbb E T(q)\ge
 \frac{1}{1-e^{-x/3}}+
 \frac{x^2 e^{-x/3}}{9(1-e^{-x/3})^2}-O(\sqrt{x})
 =\frac3x+\frac32-O(\sqrt x)
 =\frac3q-O(\sqrt q),
$$
proving (1).

## 4. Dense ternary schedules

Put $L=3^d$ and $m=L/3$. Fix a common deterministic order of the **time indices** $v\in\mathbb F_3^d$. Each player independently draws a uniform affine map $\mathbb F_3^d\to\mathbb F_3$ and, on the first $L$ days, visits the private labels given by this map in that order. Thereafter use fresh iid uniform choices. All permutations of three labels are affine, so the two physical maps are still independent uniform affine maps. Their difference is uniform affine. It has exactly $m$ zeros with probability $1-1/L$, all $L$ zeros with probability $1/(3L)$, and no zeros with probability $2/(3L)$, by distinguishing nonconstant and constant maps.

For the existence of a good **fixed** order, average over a uniform order. Conditional on $r$ zero positions, the number $J$ of detections among the first $L$ potential visits is binomial $(r,q)$, and given $J$ the marked positions form a uniform subset of size $J$. The expected first marked position is $(L+1)/(J+1)$, including value $L+1$ if there are none. The latter convention requires adding $3/q-1$ upon no mark, since the fresh restart costs $3/q$ after day $L$. Thus with $z=1-q$ the conditional mean is
$$
 C_r=(L+1)\frac{1-z^{r+1}}{(r+1)q}+(3/q-1) z^r .
$$
Here $\mathbb E(1/(J+1))$ follows by integrating $(1-q+qu)^r$ over $0\le u\le1$. The excess over $3/q$ is
$$
 C_m-3/q=2z^m-\frac{2(1-z^{m+1})}{(m+1)q},\qquad
 C_L-3/q=-\frac{2(1-z^L)}q,\qquad C_0-3/q=L .
$$
Use $q=3/L=1/m$. Weighting by the three probabilities above and taking $d\to\infty$, the resulting excess tends to
$$
 \left(\frac4e-2\right)-\frac{2(1-e^{-3})}{9}+\frac23
 =\frac4e-\frac{14}{9}+\frac{2}{9e^3}.
$$
At least one fixed order is no worse than this order-average at each $d$; no shared randomness is used. This proves (2) and contradicts universal optimality by (1).

In fact excluding $q=1$ from the requested range would not restore a universal strategy. As $q\uparrow1$ the optimal value tends to the perfect-detection value: it is bounded below by that value, and an upper bound follows by playing a perfect-detection optimizer for any fixed number of days, then restarting iid uniform. For a fixed cutoff the resulting mean is continuous at 1; taking the cutoff to infinity at 1 gives the perfect-detection value. Thus a strategy optimal for every $0<q<1$ would have to be optimal at 1 as well, by its monotonicity in $q$.
