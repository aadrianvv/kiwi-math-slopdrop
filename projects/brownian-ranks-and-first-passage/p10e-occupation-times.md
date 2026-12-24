# The occupation profile and its constant term

In the notation of [the first correction](supporting/ranks/occupation-sharp.md), write $K=K(1)$, $\beta=\beta_1(N)$ and $Y_N=N^2A_N$. We give a profile with **uniform error $o(\beta)$ on the log probability scale**.

Take a Poisson point process of initial positions $x_i>0$ with intensity $\sqrt{2/\pi}\,dx$. From each start an independent two-sided standard Brownian motion $x_i+B_i(u)$, with the two halves independent. Define
$$
 M=\int_{\mathbb R}\mathbf1_{\{x_i+B_i(u)>0\ \forall i\}}\,du,
 \quad
 g(z)=\frac1K\mathbf E\frac{(z+\log M)_+}{M}.
$$
Then
$$
 \sup_{z\in\mathbb R}
  \left|\beta^{-1}\log\Pr(Y_N\le e^{-z})+g(z)\right|
       \longrightarrow0.                                             \tag{1}
$$
Moreover
$$
 \mathbf E(1/M)=K,\qquad \mathbf E(|\log M|/M)<\infty,
 \qquad b=\frac1K\mathbf E\frac{\log M}{M}.
$$
For the fixed-dimensional coefficients from [the occupation proof](supporting/ranks/occupation.md),
$$
             c_N=1+2\beta\log N-b\beta+o(\beta).                      \tag{2}
$$

## Size bias

On each bounded interval about zero only finitely many of the Poisson paths hit zero almost surely, by reflection and the integrable Gaussian tail in the starting position. None starts at zero, so $M>0$ almost surely. By the Poisson void probability, the chance that all are positive at time $u$ is
$$
 \exp\left(-\sqrt{2/\pi}\int_0^\infty
            \Phi(-x/\sqrt{|u|})\,dx\right)=e^{-\sqrt{|u|}/\pi},
$$
with value one at zero. Thus $\mathbf EM<\infty$.

Let $Y_N^*$ have the size-biased law of $Y_N$. Since $Y_N=N^2\int_0^\infty e^{-s}H(s)\,ds$ and $\mathbf E Y_N=N^2 2^{-N}$, the size-biased path law is obtained by drawing $S\sim\mathrm{Exp}(1)$ and conditioning the stationary vector on $X(S)\in D$. We claim
$$
                         Y_N^*\ \Rightarrow\ U M,                     \tag{3}
$$
where $U$ is uniform on $(0,1)$ independently of the cloud.

Fix $S=s>0$. At time $s$ the coordinates are independent half-normal variables. By reversibility the two directions of time from $s$ are independent OU evolutions conditional on the initial vector. On $|u|\le A$ use the local clock $s+u/N^2$; for large $N$ the interval is within the original time domain. In each direction the signs are those of
$$
 x+B\big(N^2(e^{|u|/N^2}-1)\big),\qquad x=NX_i(s),
$$
with independent Brownian paths on the two halves. The initial density for $x>0$ is $\sqrt{2/\pi}\,e^{-x^2/(2N^2)}/N$. On $[0,R]$ the number of such starts is binomial converging to the corresponding Poisson count, and conditional on that number the initial positions converge jointly to independent uniform positions. With Brownian marks attached, the finite collection therefore converges to the restricted cloud in the topology of uniform convergence on compact time intervals, since the deterministic clocks tend uniformly to $|u|$. The occupation integral is continuous at the limiting paths almost surely because their zero sets have Lebesgue measure zero. The probability a discarded start above $R$ hits zero in this window is bounded, after summing over all coordinates, by $C\int_R^\infty e^{-c x^2/A}\,dx$ by reflection, also valid for the limiting cloud. Letting $R$ grow proves convergence of the local occupation integral with the weight tending uniformly to $e^{-s}$.

To remove the window, conditional on $X(s)\in D$ the chance of $X(v)\in D$ is
$$
 (1-q(|v-s|))^N,\qquad q(w)=\pi^{-1}\arccos(e^{-w/2}).
$$
For $|v-s|\le1$ this is at most $e^{-cN\sqrt{|v-s|}}$, and for greater distances it is at most $e^{-cN}$. Thus the conditional expected omitted contribution to $Y_N^*$ is at most
$$
 2\int_A^\infty e^{-c\sqrt u}\,du+N^2 e^{-cN}.
$$
This proves convergence conditional on any fixed $s>0$. Integrate bounded continuous test functions against the exponential law and use that $e^{-S}$ is uniform to obtain (3).

For every fixed $z$, the inverse size-bias identity now gives
$$
 \frac{\Pr(Y_N>e^{-z})}{\beta}
 =\frac{N^2 2^{-N}}{\beta}
   \mathbf E\frac{\mathbf1_{\{Y_N^*>e^{-z}\}}}{Y_N^*}
 \longrightarrow
 \frac1K\mathbf E\frac{(z+\log M)_+}{M}.
$$
Indeed the integrand is bounded and the limit in (3) is atomless. The convergence holds uniformly on compact $z$-intervals by monotonicity and continuity of $g$. The same holds for $-\beta^{-1}\log\Pr(Y_N\le e^{-z})$.

The first correction estimate implies $g(z)=z_++O(1)$ on the whole line, by taking the limit at each fixed $z$ with its absolute error bound. By dominated convergence on $M\ge1$ and monotone convergence on $M<1$, letting $z\to\infty$ in $g(z)/z$ gives $\mathbf E(1/M)=K$. The positive part of $(\log M)/M$ is bounded. Subtracting $z$ from $g(z)$ and again using monotone convergence on $M<1$ proves the stated integrability and $g(z)-z\to b$.

## Uniformity at large positive levels

Let $\Pi$ be the principal eigenprojection of the killed OU semigroup. We need
$$
                        1-\|\Pi1\|_2^2=o(\beta).                      \tag{4}
$$
For a dimension-independent bound on the other eigenvalues of $K_1$, take a real nonprincipal eigenfunction $f$ with eigenvalue $\lambda>0$. It changes sign by orthogonality to the positive principal eigenfunction on the surviving domain. Reverse its sign if needed so that $w=f_+$ is supported on measure at most $1/2$. Positivity preservation gives $K_1w\ge\lambda w$ on $w>0$. Domination by the free OU semigroup $P_1$ and the free spectral gap imply
$$
 \lambda\|w\|_2^2\le\langle w,P_1w\rangle
 \le e^{-1/2}\|w\|_2^2+(1-e^{-1/2})(\mathbf Ew)^2
 \le\frac{1+e^{-1/2}}2\|w\|_2^2.
$$
The [rare-event proof, (7)](p10d-orthant-hitting.md) at time one gives $Q(1)=1-\beta+o(\beta)$. Therefore $e^{-\beta}-Q(1)=o(\beta)$, and the fixed gap just proved gives (4).

Fix $Z>0$, and let $v(y)=\Pr_y(Y_N\le e^{-Z})$. We have $\|1-v\|_2^2\le\Pr(Y_N>e^{-Z})=O_Z(\beta)$. For $z\ge Z+1$ put $u=z-Z$. The contribution to $\Pr(Y_N\le e^{-z})$ from paths avoiding $D$ through time $u$ is exactly $\langle1,K_u v\rangle$, by the exponential time weight. Uniformly for these $u$,
$$
 e^{\beta u}\langle1,K_u v\rangle=\langle1,v\rangle+o_Z(\beta).
$$
In fact $I-e^{\beta u}K_u$ is a positive semidefinite contraction vanishing on the principal space. Its quadratic form at 1 is at most the left side of (4), and pairing its action on 1 with $v-1$ costs $o_Z(\beta)$ by Cauchy–Schwarz.

Paths with a visit during this prefix and occupation below the threshold contribute at most $C\beta e^{-\beta u} e^{-cZ}$. This is precisely the first-block estimate of [the first correction](supporting/ranks/occupation-sharp.md), partitioning only $[0,u]$. For a block ending at $a\le u$, the parameter in its local estimate is $z-a=Z+u-a$, so the additional factor $e^{-cZ}$ survives the geometric sum. Consequently
$$
 \limsup_{N\to\infty}\sup_{z\ge Z+1}
 \left|\beta^{-1}\log\Pr(Y_N\le e^{-z})+(z-Z)+g(Z)\right|
 \le C e^{-cZ}.
$$
Here one takes logarithms after multiplying the probability by $e^{\beta u}$, so the error is uniform even at arbitrarily large $u$. Since $g(z)-z\to b$, sending $Z$ to infinity gives the right-hand tail of (1). The left-hand tail follows by monotonicity, compact convergence and $g(z)\to0$ as $z\to-\infty$. This proves (1).

Finally, at fixed $N$ send $z\to\infty$, using $\Pr(Y_N\le e^{-z})\sim c_N e^{-\beta(z+2\log N)}$. By (1),
$$
 \beta^{-1}\log c_N-2\log N+b=o(1).
$$
Exponentiating proves (2), since $\beta(\log N)^2\to0$.
