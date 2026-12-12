# The first correction to the small-occupation probability

Use the notation of [the orthant occupation proof](occupation.md). In particular $H(s)=\mathbf1_D(X(s))$ for a stationary vector of $N$ independent Ornstein–Uhlenbeck processes with covariance $e^{-|u|/2}$, $D=(0,\infty)^N$,
$$
 A_N=\int_0^\infty e^{-s}H(s)\,ds,\qquad
 \beta=\beta_1(N)\sim K(1)N^2 2^{-N}.
$$
We prove the following expansion, uniformly for **all** $t\ge0$ as $N\to\infty$,
$$
 \boxed{\displaystyle
 \Pr(A_N\le e^{-t})
 = e^{-\beta(t-2\log N)_+}\,[1+O(\beta)] .}                       \tag{1}
$$
Equivalently, relative to $e^{-\beta t}$, the ratio is
$$
 1+\beta\min(t,2\log N)+O(\beta).
$$
In particular the fixed-dimensional small-occupation coefficient in the occupation proof satisfies
$$
 c_N=1+2\beta\log N+O(\beta),
 \qquad c_N-1\sim 2K(1)N^2 2^{-N}\log N.
$$
All estimates below are for sufficiently large $N$. We use the notation $K_u$ for the killed semigroup, $Q(u)$ for the stationary probability of avoiding $D$ through time $u$, and the bounds
$$
 \|K_u\|_{2\to2}=e^{-\beta u},\qquad
 e^{-\beta(u+4)}\le Q(u)\le e^{-\beta u}.
$$

## Lower bound

Put $u=(t-2\log N)_+$ and let $E$ denote avoidance through time $u$. For $s\ge u$,
$$
 \mathbf E[\mathbf1_E H(s)]\le Q(u)2^{-N}.
$$
Indeed, given $X(u)$ the future event is increasing in the state and the conditional probability of past avoidance is decreasing, by time reversibility and the order-preserving OU representation. The conditional past and future are independent, and the product Gaussian law of the state gives the claimed sign by Harris's inequality. This argument also applies when $u=0$. On $E$ the occupation integral starts no earlier than $u$. Integration followed by Markov's inequality gives
$$
 \Pr(A_N\le e^{-t})\ge Q(u)(1-2^{-N}e^{t-u})
                 \ge e^{-\beta u}(1-O(\beta)).
$$

## A visit with very little occupation in a short block

Fix a block length $1\le d\le2$. For $L=2\log N+z$ with $z\ge0$, let $G$ be the event of a visit to $D$ on $[0,d]$ with
$$
                  \int_0^d H(s)\,ds\le e^{-L}.
$$
We show for an absolute $c>0$ that
$$
                     \Pr(G)\le C\beta e^{-cz}.                      \tag{2}
$$
Take $h=2e^{-L}$ and $a=\sqrt{(1+z)h}$, so $Na=\sqrt{2(1+z)}e^{-z/2}$ is bounded.

For one stationary coordinate the probability of hitting zero in a length-$v$ interval, $0<v\le1$, is at most $C\sqrt v$. The probability of visiting $[0,b]$ is at most $C(b+\sqrt v)$ for $b\ge0$, and the probability of ever being positive is at most $1/2+C\sqrt v$. These follow by writing the coordinate as $e^{-s/2}(X(0)+B(e^s-1))$ with independent initial Gaussian, bounding its density and using the expected Brownian maximum. Thus a visit confined to the final segment of length $h$ has probability at most
$$
 CN\sqrt h\,(1/2+C\sqrt h)^{N-1}\le C 2^{-N}e^{-z/2},
$$
since some coordinate must hit zero there and each other coordinate must be positive at some time there.

On $[0,d-h]$ consider visits to $D$ and to $(a,\infty)^N$. Their probabilities differ by at most
$$
 C \beta Na.
$$
To see this, write $P$ for the stationary path law, and $V$ for a visit to $D$ on this interval. Shift the path down by $a$ in each coordinate. On the independent initial Gaussian and Brownian drivers the shift changes the initial mean by $-a$ and introduces drift $-a/2$ in each Brownian coordinate. Its likelihood ratio has the form $Z=\exp(\sigma Y-\sigma^2/2)$, where $Y$ is standard normal and $\sigma^2=Na^2(1+(d-h)/4)$. Hence
$$
 \|Z-1\|_N\le \|\sigma Y-\sigma^2/2\|_{2N}\|1+Z\|_{2N}
           \le C Na
$$
by Gaussian moments and $N\sigma^2=O(1)$. By Hölder the probability difference is at most $C Na\,P(V)^{1-1/N}$. Here $P(V)\le1-Q(d)\ll\beta$ and $\beta^{-1/N}=O(1)$, proving the estimate. The two visit events are nested, so their probability difference bounds the event of a visit missing the deeper orthant.

Now let $\tau$ be the first hit of $[a,\infty)^N$, including time zero. We need a bound on the number of coordinates close to zero at this random time. For $y\ge0$,
$$
 \mathbf E\left[\mathbf1_{\{\tau\le d-h\}}
            \#\{i:X_i(\tau)\le y/N\}\right]\le C(1+y)\beta.       \tag{3}
$$
Partition the block into at most $2N^2+1$ intervals of length at most $N^{-2}$. For a specific coordinate counted on the left and the interval containing $\tau$, that coordinate must visit $[0,y/N]$ and every other coordinate must be positive somewhere on that interval. By independence and the single-coordinate estimates the expectation is at most
$$
 C N^2\cdot N\cdot\frac{1+y}{N}(1/2+C/N)^{N-1}
       \ll (1+y)N^2 2^{-N}.
$$
This proves (3) without assuming independence at the hitting time.

Starting from a positive value $x$, the probability to hit zero within $h$ is at most $C\exp(-c x^2/h)$ by reflection. On $\tau\le d-h$ all coordinates are at least $a$. By the strong Markov property the probability of this event and an exit from $D$ within the following time $h$ is therefore at most
$$
 C\mathbf E\left[\mathbf1_{\{\tau\le d-h\}}
               \sum_i e^{-c X_i(\tau)^2/h}\right]
 \le C'\beta e^{-c'(1+z)}.
$$
Indeed, save half the exponential using $a^2/h=1+z$, then split the rest into shells $j\le NX_i(\tau)<j+1$. By (3) and $N^2h\le2$, the shell bounds sum to at most $C\beta\sum_{j\ge0}(j+2)e^{-cj^2/4}$. Without such an exit the occupation time exceeds $e^{-L}$, since $h=2e^{-L}$. The three estimates prove (2).

## First block of entry

For $u=(t-2\log N)_+<1$ the trivial probability bound gives the upper estimate in (1). Otherwise partition $[0,u]$ into consecutive blocks of lengths between one and two. The paths avoiding $D$ throughout contribute at most $e^{-\beta u}$. If the first block with a visit is $[v,b]$, then $A_N\le e^{-t}$ forces the unweighted occupation in that block to be at most $e^{-(t-b)}$, so (2) applies with $z=u-b$.

By reversibility and the Markov property, the probability of prefix avoidance and this block event is bounded above by
$$
 \mathbf E_\mu\left[(K_v1)(X(0))\mathbf1_G\right]
 \le \|K_v1\|_N\Pr(G)^{1-1/N}.
$$
For $v=0$ use the constant one for the empty prefix. Set $q=2\log N$. For $v\ge q$, domination by the free OU semigroup on the last $q$ units and Gaussian hypercontractivity $L^2\to L^N$ give
$$
 \|K_v1\|_N\le\|K_{v-q}1\|_2\le e^{-\beta(v-q)}.
$$
For $v<q$ the same final bound follows from $K_v1\le1$. Consequently the contribution of the block is at most
$$
 C\beta e^{-\beta(v-q)}e^{-c z/2}
 \le C'\beta e^{-\beta u}e^{-cz/4},
$$
since $u-v\le z+2$, $\beta q=o(1)$ and $\beta\to0$. Summation over the block endpoints is geometric. This proves (1).
