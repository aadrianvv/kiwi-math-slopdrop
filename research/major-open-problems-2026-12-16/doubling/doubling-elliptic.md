# Same-centre doubling is equivalent to elliptic Harnack and to a local Cheng–Yau estimate under Ollivier contraction

## 1. Statement

Let $\mathcal G$ be any class of connected simple graphs, finite or infinite, with $1\le d_x\le D$ and nonnegative Ollivier curvature for the half-lazy simple random walk $Q=(I+P)/2$. Equivalently $Q$ contracts the graph Lipschitz seminorm, or contracts $W_1$. Put $\pi(x)=d_x$, $V_x(r)=\pi B(x,r)$, $\Delta=Q-I$, and $a_t(x)=\mathbb E_x d(x,X_t)$. Balls are closed and radii below may be taken to be positive integers. A function harmonic on a ball is defined on it and its neighbors and satisfies $Qh=h$ there.

The following assertions, each with a uniform finite constant on the class, are equivalent:

1. Same-centre volume doubling $V_x(2r)\le C V_x(r)$.
2. First-moment diffusion $a_t(x)\le C\sqrt t$.
3. Local Cheng–Yau: if $h$ is positive harmonic on $B(x,2r)$, then $|\ln h(y)-\ln h(x)|\le C/r$ whenever $y\sim x$.
4. Elliptic Harnack: $\sup_{B(x,r)} h\le C\inf_{B(x,r)} h$ for positive $h$ harmonic on $B(x,2r)$.
5. The same elliptic Harnack comparison just for Green functions killed on exiting finite balls, on doubled test balls contained in the killing domain and not containing the pole.

The hard implication here is that *even the restricted elliptic test forces doubling*. Failure produces positive harmonic functions whose Harnack ratios grow exponentially in the squared displacement record. None of the equivalent uniform bounds is asserted unconditionally.

[Bai–Cheng–Hua](https://arxiv.org/pdf/2612.13096#page=3) prove positive Liouville and explicitly note the open Cheng–Yau estimate and volume doubling. [Barlow](https://arxiv.org/abs/math/0309052) relates elliptic Harnack to annular Green-function comparisons and notes that elliptic Harnack does not generally imply volume doubling. Our use of curvature is essential. The TV input is due to [Münch](https://arxiv.org/abs/1907.13514). [Zhou, Theorems 2.5–2.6](https://arxiv.org/pdf/2607.27162#page=5), already give the positive-moment diffusion-to-doubling direction using log-Harnack; the argument below reproves the first-moment case and uses the controlled hitting refinement for the local estimates. Compare also the companion [local duality argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/work-research-hutchcroft-munch/research/hutchcroft-munch/stationary/local-duality.md).

## 2. Coupling and spread

At any pair of distinct vertices of distance $s$, couple the next steps with expected distance at most $s$ and probability at least $\rho=1/(2D^2)$ of decreasing distance. Indeed an optimal plan can use atom weights in multiples of $1/(2\operatorname{lcm}(d_x,d_y))$ by splitting into equal atoms and the finite assignment theorem. If no pair shortens, all occupied pairs have distance $s$. Take a neighbor $x'$ one closer to $y$, and replace one common unit of $x'\to z,w\to y$ by $x'\to y,w\to z$. The new distances are $s-1$ and at most $s+1$, so cost does not increase. After meeting, couple identically.

Write $\sigma$ for the coupling time. The distance is a supermartingale, with jumps of magnitude at most two and second moments of increments at least $\rho$ before coalescence. Stop at 0 or the first value at least $L>s$. The probability of an upper exit is at most $s/L$. The function $u\mapsto u(2L+2-u)$ is nonnegative up to and at stopping and its conditional drift is at most $-\rho$ before stopping, so the expected stopping time is at most $(2L+2)s/\rho$. Taking $L=\lceil\sqrt{\rho t}\rceil$ and the trivial bound if $L\le s$ gives
$$
 \|Q_x^t-Q_y^t\|_{\rm TV}\le \Pr(\sigma>t)\le C_D s/\sqrt t. \tag{1}
$$

There is a deterministic point $m_t(x)$ with
$$
 \mathbb E_x d(X_t,m_t(x))\le C_D\sqrt t. \tag{2}
$$
This does not put $m_t(x)$ near $x$. To prove it, let $\mu_i=Q^{t-i}_{X_i}$ be the martingale of conditional terminal laws, $\eta_i=\mu_i-\mu_{i-1}$, and write $\mathcal B(\mu,\nu)=\sum d(v,w)\mu(v)\nu(w)$. The final conditional law is a point mass. Bilinearity and the zero conditional means of the increments show
$$
 \mathcal B(\mu_0,\mu_0)=-\sum_{i=1}^t\mathbb E\,\mathcal B(\eta_i,\eta_i).
$$
For any zero-mass signed measure $\eta$, the function $v\mapsto\sum_w d(v,w)\eta(w)$ is $\|\eta\|_1$-Lipschitz. Thus $|\mathcal B(\eta,\eta)|\le\|\eta\|_1\|\eta\|_{\rm KR}$, the last norm being the dual Lipschitz norm. At step $i$ the preceding conditional law is a mixture over the possible new starts of diameter at most two, giving $\|\eta_i\|_{\rm KR}\le2$ by contraction and $\|\eta_i\|_1\le C_D/\sqrt{t-i+1}$ by (1), including the trivial last step. Sum and average over one independent terminal point to obtain (2).

## 3. Large displacement forces exponential elliptic failure

For any $T,o$ put $R=a_T(o)>0$ and $A=R/\sqrt T$. With $F=d(o,\cdot)$ and $v=T^{-1}\sum_{j=0}^{T-1}Q^jF$, we have $\operatorname{Lip}v\le1$ and $\Delta v=(Q^TF-F)/T$. Thus
$$
 \Delta v\ge\lambda:=R/(2T)\quad\text{throughout } B(o,R/4). \tag{3}
$$
In particular for every finite $S\subseteq B(o,R/4)$ the edge boundary has size at least $2\lambda\pi(S)$, by summing $\pi\Delta v$ over $S$. At each unit enlargement of a ball lying in this region, the new degree mass dominates this edge boundary. Hence
$$
 V_y(2r)\ge (1+2\lambda)^r V_y(r)\ge e^{\lambda r}V_y(r)
 \quad\text{if } B(y,2r)\subseteq B(o,R/4).
 \tag{4}
$$
For $y=o$, $r=\lfloor R/8\rfloor$ this already shows (1) of §1 implies (2) there.

Assume uniform diffusion fails. On individual graphs and finite horizons take arbitrarily large records $\sup_{x,1\le t\le N}a_t(x)/\sqrt t$ and choose $o,T\le N$ attaining at least half the record (the restriction $T\le N$ is on the time). Thus $A\to\infty$ and
$$
 a_j(x)\le 2A\sqrt j,\qquad j\le T,\ \text{all }x.
$$
Write $D_0=B(o,\lfloor R/8\rfloor)$, $\tau$ for its first exit time. By (3), $D_0$ cannot be the whole graph. Optional stopping applied up to $\tau\wedge n$ gives
$$
 \lambda\mathbb E_o(\tau\wedge n)
 \le\mathbb E_o[v(X_{\tau\wedge n})-v(o)]
 \le R/8+1.
$$
Consequently $\mathbb E_o\tau\le T$ for all large records.

Fix $\epsilon=2^{-16}$, $u=\lfloor\epsilon T\rfloor$. Contraction gives $W_1(Q_o^j,Q_o^{j+k})\le a_k(o)$ and in particular subadditivity of $a_t(o)$. Write $T=qu+b$, $0\le b<u$. Since $a_b(o)\le 2\sqrt\epsilon R$, we obtain
$$
 \epsilon R/3\le a_u(o)\le 2\sqrt\epsilon R=R/128
$$
for large records. Also $\Pr_o(\tau\le u)\le 1/10$: conditional on an exit by $u$, the expected distance to $o$ at time $u$ is at least $R/8-2\sqrt\epsilon R$ by strong Markov and the all-start record bound. Compare to the upper bound $R/128$.

Choose $y=m_u(o)$ by (2). Since $\sqrt u=o(R)$,
$$
 \epsilon R/4\le d(o,y)\le R/64
$$
for large records. Let $r=\lfloor 2^{-21}R\rfloor$ and $w=\lfloor 2^{-60}T\rfloor$. Thus $B(y,4r)$ is contained in $D_0$ and avoids $o$. For every $u-w\le j\le u$, contraction and (2) give
$$
 \mathbb E_o d(X_j,y)\le C_D\sqrt u+2A\sqrt w\le r/10
$$
for large records. Therefore $\Pr_o(X_j\in B(y,r),\,j<\tau)\ge 4/5$. The killed Green column
$$
 h(z)=\pi(z)^{-1}\mathbb E_o\sum_{0\le j<\tau}1_{\{X_j=z\}}
$$
is strictly positive in $D_0$ by connectedness of the ball and harmonic there off $o$ by reversibility, taking zero values outside. In particular it is positive on the doubled test ball and all its neighbors. Its degree integral on $B(y,r)$ is at least $cT$ for a fixed numerical $c>0$, whereas the total degree integral is at most $T$. By (4),
$$
 \frac{\sup_{B(y,2r)}h}{\inf_{B(y,2r)}h}
 \ge c\,\frac{V_y(2r)}{V_y(r)}
 \ge c\,e^{c' A^2}
$$
for a fixed numerical $c'>0$ and all large records. This contradicts even assertion (5) of §1. The source and test balls are not concentric.

Assertion (4) implies (5): if a test ball touches the killing boundary, apply the estimate to the column plus a positive constant on the ball and its neighbors and let that constant tend to zero. Assertion (3) implies (4) by summing along shortest paths to the centre, applying the log-gradient estimate at radius $\lfloor r/2\rfloor$ at each intermediate point. Bounded radii use the neighboring positive harmonic ratio bound $2D$. It remains to derive (1) and (3) of §1 from uniform diffusion.

## 4. Diffusion gives doubling and interior estimates

Suppose now that $a_t(x)\le B\sqrt t$ everywhere, $B\ge1$. Constants below may depend on $B,D$.

**Maximal displacement and controlled hitting.** From every start,
$$
 \Pr_x\left(\max_{0\le j\le n} d(X_j,x)\ge l\right)
 \le C e^{-c l^2/n}. \tag{5}
$$
In fact the Doob martingale for $d(X_n,x)$ has conditional ranges of increments at most two by contraction. Its starting expectation is at most $B\sqrt n$; when the distance first reaches $l$, its value is at least $l-B\sqrt n$ by the diffusion bound. The exponential maximal martingale inequality gives (5) for $l\ge4B\sqrt n$, and increasing $C$ covers smaller $l$.

There are $c_0>0$ and $K\ge4$ such that from any $z\in B(x,2r)$ the walk hits $B(x,r)$ before leaving $B(x,Kr)$ with probability at least $c_0$. For large $r$ take $t=\lfloor r^2/(64B^2)\rfloor\ge16r$ and $\delta=16r/t$. Couple a natural walk from $x$ and a controlled walk from $z$. Before meeting, with probability $1-\delta$ use the contractive coupling; otherwise advance the controlled walk one step toward the present natural walk and give the natural walk its ordinary step. The expected distance decreases by at least $\delta/2$, since a half-lazy step has mean length $1/2$. Couple identically after meeting. Thus the probability of not meeting by time $t$ is at most $1/4$. The natural endpoint is in $B(x,r)$ with probability at least $7/8$, so the controlled endpoint is there with probability at least $1/2$.

Conditional on its own past the controlled step is $(1-\delta)Q_v+\delta\nu$ with $\nu$ supported on the closed neighborhood. Its density has second moment at most $1+2D\delta^2$ under $Q_v$. Multiply the successive conditional densities and apply Cauchy–Schwarz to see
$$
 Q_z^t(B(x,r))\ge \tfrac14 \exp(-2D\delta^2t)\ge c_1>0 .
$$
Summing with degree weights over $z\in B(x,2r)$ and using reversibility gives doubling. By (5), taking $K$ large makes the probability of exiting $B(x,Kr)$ by $t$ at most $c_1/2$. This gives the hitting claim. For bounded $r$, a prescribed geodesic and the degree bound give the hitting probability and doubling directly.

**Interior Lipschitz bound.** For $h$ bounded on the closed ball $B(x,L+1)$ and harmonic on $B(x,L)$,
$$
 |h(a)-h(b)|\le C \|h\|_{\infty,B(x,L+1)}\, d(a,b)/L,\qquad
 a,b\in B(x,L/2). \tag{6}
$$
Use the coupling (1) stopped at the first exit of either walk, meeting, or time $L^2$. The probability of no meeting by $L^2$ is at most $C_D d(a,b)/L$. To bound exit before meeting, split the time interval at $t_j=\lfloor L^2 2^{-j}\rfloor$ down to the first zero. On $[t_{j+1},t_j]$ give either walk displacement budget $l_j=c_* L2^{-j/4}$ from the start of that block, with $c_*>0$ chosen so $\sum l_j<L/2$. Exit requires exceeding one of these budgets on a block entered before meeting. By (1) the probability of surviving to that block is at most $C_D d(a,b)2^{j/2}/L$ (take $a\ne b$ and enlarge the constant for $t_{j+1}=0$). By (5) the conditional probability of an excess by either walk is at most $C e^{-c2^{j/2}}$, since $t_j-t_{j+1}\le L^2 2^{-j}$. Summing gives $C d(a,b)/L$. Optional stopping of each harmonic observable proves (6).

**Elliptic Harnack.** For positive $h$ harmonic on $B(x,2r)$, all $a\in B(x,r)$, $z\in B(x,\lfloor3r/2\rfloor)$ and integer $0\le s\le r$, there exist constants $c_2,\alpha>0$ such that
$$
 \Pr_a(\text{hit } B(z,s)\text{ before exiting } B(x,2r))
 \ge c_2((s+1)/r)^\alpha. \tag{7}
$$
Indeed, for large $r$ set $l=\lfloor r/(8K)\rfloor$. Follow centres along the path from $a$ through $x$ to $z$ with successive spacings at most $l$. From the preceding radius-$l$ ball one is within $2l$ of the next centre. Apply the controlled hitting bound at most $1+3r/l$ times; every enlarged ball is inside $B(x,2r)$. At $z$ successively reduce the radius by taking ceilings of halves until reaching $s$ or 1, using the same bound at $z$ each time (target $s$ directly when it is between the old and halved radii). If $s=0$ take one additional inward step when needed. This takes at most $O(1)+\log_2(r/(s+1))$ stages after the initial bounded number. Small $r$ again follow by a prescribed path.

Choose $z$ maximizing $l_z^\alpha h(z)$ on $B(x,\lfloor3r/2\rfloor)$ where $l_z=1+\lfloor3r/2\rfloor-d(x,z)$. Throughout $B(z,l_z/2)$ the function is at most $2^\alpha h(z)$. Thus by (6), with $L=\lfloor l_z/3\rfloor$, for some fixed small $\eta>0$ one has $h\ge h(z)/2$ on $B(z,\lfloor\eta l_z\rfloor)$; for bounded $l_z$ shrink $\eta$ so this ball is a singleton. Combining (7) and optional stopping gives
$$
 h(a)\ge c_3 (l_z/r)^\alpha h(z)\ge c_4\sup_{B(x,r)} h.
$$
One may stop at bounded times first and retain just the hitting contribution. This proves elliptic Harnack. Applying (6) at the centre with $L=\lfloor r/2\rfloor$, then using elliptic Harnack on $B(x,r)$, gives the claimed log-gradient bound by dividing the difference by the smaller of the two neighboring positive values. This completes the equivalence.
