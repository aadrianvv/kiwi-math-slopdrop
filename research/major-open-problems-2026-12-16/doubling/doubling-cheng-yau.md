# A local positive harmonic gradient estimate with only a polylogarithmic loss

**Theorem.** Let $G$ be a connected simple graph of degree at most $D$, with nonnegative half-lazy Ollivier curvature. For constants $C_D,B_D$ depending only on $D$, whenever $h$ is positive on $B(o,R+1)$ and simple-walk harmonic on $B(o,R)$, $R\ge2$, then
\[
 \max_{v\sim o}\frac{|h(v)-h(o)|}{h(o)}
       \le C_D\frac{(\log(2+R))^{B_D+1}}{R}.                   \tag{1}
\]
In fact, for sufficiently large $R$,
\[
   h(x)/h(y)\le C_D\qquad
    (x,y\in B(o,R/4),\ d(x,y)\le R/(\log R)^{B_D}).             \tag{2}
\]
Thus for every $\eta>0$ the right side of (1) is $O_{D,\eta}(R^{-1+\eta})$. This is **not** the scale-invariant Cheng–Yau estimate $C_D/R$, nor uniform volume doubling. The logarithmic exponent below is very large; the result concerns the dependence on $R$ for fixed $D$.

Use $D\ge2$ without loss, $P$ the simple kernel, $K=(3I+P)/4$, $P_t=e^{t(P-I)}$. Put
\[
 p=1+1600D,\quad \theta=1/(8p),\quad
 \lambda=1+\theta/2,\qquad
 B_D=3+\frac{\log128}{\log\lambda}.
\]
The positive Liouville theorem, global linear-growth gradient estimate and polynomial ratio method are due to [Bai–Cheng–Hua](https://arxiv.org/pdf/2612.13096#page=3); see in particular Lemma 3.2 and §4. They identify the Cheng–Yau estimate and doubling as open. Our input beyond this work is the [power Harnack inequality](doubling-power-harnack.md) and a moving-pair amplification argument. Only the elementary meeting estimate in [the heat-gradient note, §1](doubling-power-gradient.md) is needed, not its terminal gradient theorem.

## 1. Two elementary local bounds

We record carefully the scales and the allowed dependence of constants. The absolute polynomial growth estimate of [Ding–Liu–Zhou](https://arxiv.org/pdf/2612.15157#page=2) gives $|B(v,m)|\le C_D(1+m)^{N_D}$ uniformly. For the $K$ walk from $v$, every $m\ge1$ and $a>0$,
\[
  \mathbb P_v\!\left(\max_{j\le m} d(v,X_j)\ge a\right)
     \le C_D (1+m)^{N_D+1}\exp(-a^2/(2m)).                   \tag{3}
\]
For example expand $s^j=\mathbb E[T_{|S_j|}(s)]$ on $[-1,1]$ using the Chebyshev polynomial $T_l(\cos u)=\cos(lu)$ and ordinary symmetric one-dimensional random walk $S_j$. The operator $T_l(K)$ has norm at most one on the degree-weighted $\ell^2$ space by self-adjointness, and its entries are zero at distance $>l$. Thus $K^j(v,w)\le\sqrt D\,\mathbb P(|S_j|\ge d(v,w))$. Apply the elementary walk tail inequality and sum over $j$ and the support ball. In particular (3) is smaller than **every fixed inverse power of $R$** for large $R$ if $m\le C_D R^2/(\log R)^4$ and $a\ge c_D R/\log R$, or if $m\le C_D a^2/(\log R)^2$, $a\le R$.

Write $U=B(o,3R/4)$. For $x,y\in B(o,R/2)$ and
\[
                       1\le r=d(x,y)\le R/(\log R)^2,         \tag{4}
\]
we have
\[
                H=h(x)/h(y)\le R^{A_D},\qquad H\le D^r       \tag{5}
\]
for all sufficiently large $R$, with for example $A_D=2N_D+3$. The latter follows from the neighboring ratio bound $h(z')\le D h(z)$ at a harmonic point $z$ and the containment of a shortest path. For the former use $m=\lceil C_D r^2\rceil$ with constant large enough that the $K^m$ laws from $x,y$ have overlap at least $1/2$, by (2) of the heat-gradient note and the triangle inequality for total variation. Reversibility, Cauchy–Schwarz on the overlap supported in $B(x,m)$ and polynomial growth give
\[
          K^{2m}(y,x)\ge [4D |B(x,m)|]^{-1}
                   \ge c_D(1+m)^{-N_D}.
\]
By (3), the probability to have left $U$ from $y$ by $2m$ is negligible compared with this. Stop $h$ upon leaving $U$; its nonnegative martingale expectation bounds $h(x)$ times the probability of reaching $x$ at $2m$ without leaving. This proves (5).

## 2. A large ratio forces a rare higher hit

Assume (4) and
\[
        L=\log H\ge L_D,\qquad
        L_D=\max\{10p,\ \theta^{-1}\log(4D),\
                                   2\theta^{-1}\log8\}.
\]
Set
\[
                   t=64p r^2/L,\qquad n=\lceil16t\rceil .
\]
Then $t\ge1$ by $L\le r\log D$, and $n\le 17t\le C r^2$. Use an independent Poisson clock $N$ of mean $4t$ on $K$ steps, so the endpoint law is $P_t$. The elementary exponential Markov bound with parameter 1 gives
\[
               \mathbb P(N>n)\le e^{-9t}.
\]
By $L\le r\log D$, $9t/L\ge576p/(\log D)^2$, which is at least 2 for $D\ge2$ (use $(\log D)^2\le D$). Thus this tail is at most $H^{-2}$. By (3) the probability from either starting point of leaving $U$ by $n$ steps is smaller than every fixed inverse power of $R$ and in particular $\le H^{-2}$ by (5). These estimates are uniform over the pairs in (4).

Let $E=\{z\in U:h(z)\ge h(x)/4\}$. From $y$, optional stopping at exit gives
\[
                P_t\mathbf1_E(y)\le 4/H+2H^{-2}\le5/H .
\]
Indeed on paths not exiting by $N$ apply Markov to the stopped harmonic value, with the other paths covered by the two tails. The same-time power Harnack inequality yields
\[
 P_t\mathbf1_E(x)\le \exp(\Psi_t(r))(5/H)^{1/p}
       \le 5^{1/p} H^{-3/(4p)},
 \quad \Psi_t(r)=\sqrt{L/(64p)}+L/(64p)\le L/(4p).
\]
In particular $H^\theta P_t\mathbf1_E(x)\le1/4$.

Start the $K$ walk at $x$. Stop at the first hit of $h\ge h(x) H^\theta$ or the first exit from $U$, whichever comes first; write the time as $\sigma$. Up to and including this stop the values do not exceed $D h(x)H^\theta$ by the neighboring ratio bound, so no assumption on a maximum over a distant boundary is needed. Taking expectation at $\sigma\wedge N$ (condition first on $N$), and separating $N<\sigma$ according to membership in $E$, gives
\[
         1\le \tfrac14+H^\theta P_t\mathbf1_E(x)
                     +D H^\theta \mathbb P_x(\sigma\le N).
\]
Hence the event $A$ of hitting this threshold by time $n$ **strictly before exiting $U$** has probability
\[
           \alpha\ge (2D)^{-1}H^{-\theta}-2H^{-2}
                           \ge (4D)^{-1}H^{-\theta}.          \tag{6}
\]

## 3. Conditioning one walk without biasing the other

Condition the first $n$ steps from $x$ on $A$ and let $\tau\le n$ be the first threshold hit. Write $V_i$ for the total variation distance between the next conditioned transition, given the path to time $i$, and the ordinary transition from its current vertex. The chain rule for relative entropy and Pinsker give
\[
        2\sum_{i<n}\mathbb E_A V_i^2
                    \le\log(1/\alpha)\le2\theta L.            \tag{7}
\]
The first equality behind this bound is that the conditioned path has density $\mathbf1_A/\alpha$ relative to the untreated path. Only finite histories with positive conditional probability are relevant.

Jointly construct an **untreated** walk $Y$ from $y$. At each step maximally couple the conditioned update of $X$ to an auxiliary ordinary update from $X_i$; their expected distance is at most $2V_i$. Glue the auxiliary update to an ordinary update from $Y_i$ with expected distance at most $d(X_i,Y_i)$ by the $W_1$ contraction for $K$. Given the enlarged past, the marginal update of $X$ is still its prescribed conditioned transition, and that of $Y$ is exactly $K(Y_i,\cdot)$. Therefore the expected distance at the joint stopping time $\tau$ satisfies
\[
 \mathbb E_A d(X_\tau,Y_\tau)
    \le r+2\sum_{i<n}\mathbb E_A V_i
    \le r+\sqrt{2n\log(1/\alpha)}
    \le r+\sqrt{4\cdot17\cdot64p\theta}\,r\le25r.               \tag{8}
\]
Here one sums the one-step conditional drift inequalities with the predictable indicators $\mathbf1_{\{i<\tau\}}$, then uses Cauchy–Schwarz and (7).

There is positive probability of all the following:
* $d(X_\tau,Y_\tau)\le128r$ by (8);
* $\max_{j\le n}d(y,Y_j)\le R/\log R$ by (3);
* until time $n$ or first exit from $U$, the values of $h(Y_j)$ are at most $8h(y)$ by the nonnegative stopped martingale maximal inequality.

Indeed their failure probabilities are at most $25/128$, $o(1)$ and $1/8$ respectively, because the $Y$ law was not conditioned. On the second event $Y$ stays in $U$ for large $R$. Thus we have a deterministic new pair $x'=X_\tau,y'=Y_\tau$ with
\[
 \begin{gathered}
  d(x',y')\le128r,\qquad d(y',y)\le R/\log R,\\
        \log(h(x')/h(y'))\ge(1+\theta)L-\log8
                                      \ge\lambda L.           \tag{9}
 \end{gathered}
\]
In particular the two vertices are distinct. We have not assumed that every point of the conditioned path is well inside $U$; the location in (9) is recovered by the untreated walk.

## 4. Iteration and the gradient

If (2) fails with $C_D=e^{L_D}$, start with such an ordered pair and apply (9) for
\[
               J=\lceil\log(A_D\log R)/\log\lambda\rceil+1
\]
rounds. Every pair encountered satisfies the spatial requirements of (4): indeed $128^J R/(\log R)^{B_D}\le R/(\log R)^2$ for all sufficiently large $R$, and the cumulative displacement of $y$ is at most $JR/\log R=o(R)$, so both points remain in $B(o,R/2)$. The final log ratio is $>A_D\log R$, contradicting (5). This proves (2).

Finally let $s=R/(2(\log R)^{B_D})$ and couple walks from $o$ and an adjacent $v$ as in §1. Stop both at their first meeting, first exit of either from $B(o,s)$, or time $m=\lfloor s^2/(\log R)^2\rfloor$, whichever comes first. Both stopped values have expectations equal to the respective initial values, and are at most $C_D h(o)$ by (2), including the one-step overshoot. The difference vanishes on meeting, the two exit probabilities by $m$ are smaller than every inverse power of $R$ by (3), and the probability of no meeting by $m$ is $\le C_D/\sqrt m$. This gives (1) for large $R$. The remaining bounded range is absorbed by the neighboring ratio bound. In particular the estimate is local, with no growth assumption on $h$ outside its harmonicity ball.

A narrower type of local estimate in [Bai–Cheng–Hua, Theorem 4.5](https://arxiv.org/pdf/2612.13096#page=17) controls gradients by an oscillation at certain good radii. The result here is relative to the harmonic value and valid at every sufficiently large radius, at the cost of the logarithmic factor. Both use the known meeting mechanism; the additional input here is power Harnack with repeated moving-pair amplification.
