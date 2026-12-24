# A relative Gaussian estimate above the central window

Keep the notation of [the central proof](../../p10g-inversions.md). In the growing range
$$
          z=(m-\mu_N)/\sigma_N\to\infty,\qquad z=o\big((N/\log^3 N)^{1/4}\big)
$$
we have
$$
             b_m(N)\sim (\sqrt3/\pi)z\varphi(z).
$$
We prove the matching fixed-interval hit probability for independent stationary Ornstein–Uhlenbeck coordinates. The transfer inequality (1) in the central proof then gives the equivalent by letting the fixed interval length $T$ tend to infinity.

Write $L=\log N$, $s^2=\operatorname{Var} A_N(0)=\sum_i (N+1-2i)^2/12$, so $s/\sigma_N=1+O(N^{-1})$. Take a deterministic grid on $[0,T]$ with $O_T(N^{12})$ points and mesh at most $N^{-12}$. Put $B=A_N/s$.

## Relative replacement on the grid

We first show that for any $u=z+o(1/z)$,
$$
          \Pr\{\max_{\rm grid} B\ge u\}\sim H_T(z),
       \qquad H_T(z)=T(\sqrt3/\pi)z\varphi(z).                      \tag{1}
$$
This holds for the Gaussian process $G$ of the central proof, by Pickands' theorem there. Indeed the continuous maximum differs from the grid maximum by at most $N^{-1}$ except with probability $O_T(e^{-cN^9})$. Bisect the grid intervals successively, bounding all increments in intervals of length at most $2^{-r}N^{-12}$ at level $r$ by $c_0 N^{-1}2^{-r/4}$. The increment variance is at most $C 2^{-r}N^{-12}$, so a union bound over $O_T(N^{12}2^r)$ intervals and all $r\ge0$ proves the assertion by continuity for small $c_0$. The same Gaussian process has $\mathbf E\exp(\sup_{[0,T]}|G|)<\infty$ by the two-sided tail from Pickands' theorem.

Choose $K\to\infty$ so slowly that $z^4 L^3 K^7/N\to0$. For a grid vector $v$ put
$$
 \tau=zK,\qquad \beta=z L K^2,\qquad
 S(v)=\beta^{-1}\log\sum_j e^{\beta v_j},\qquad
 F_u(v)=\frac1{1+\exp(-\tau(S(v)-u))}.
$$
Then $0\le S(v)-\max_j v_j\le O_T(L/\beta)=o(1/z)$.
For the Gaussian vector, $\mathbf E F_u(G)\sim H_T(z)$. Indeed this is the tail at $u$ of $S(G)+Y/\tau$ for an independent standard logistic random variable $Y$. For each fixed $Y$ the conditional tail has the claimed equivalent by the Gaussian grid estimate. For $0\le Y\le z\tau/2$, the continuous maximum bound from Pickands' theorem gives ratio to $H_T(z)$ at most $C_T e^{Y/K}$, by taking the threshold $u-Y/\tau-O_T(L/\beta)$. For negative $Y$ use monotonicity. The probability of $Y>z\tau/2$ is negligible relative to $H_T(z)$, so dominated convergence applies.

Replace the independent summands of $B$ one at a time by centered Gaussian grid vectors of the same covariances. The Gaussian replacements are independent copies of $G$ multiplied by $(N+1-2i)/(\sqrt{12}s)$. They sum in law to $G$. Both kinds of summand are symmetric in law by oddness of $f$. We claim each replacement changes the expectation of $F_u$ by a relative $O_T(\tau\beta^3/N^2)$.

Indeed for any direction $h$, $g(t)=F_u(v+th)$ satisfies
$$
 |g^{(4)}(t)|\le C\tau\beta^3\|h\|_\infty^4 g(t),
 \qquad e^{-\tau\|h\|_\infty}g(0)\le g(t)\le e^{\tau\|h\|_\infty}g(0)
                       \quad (0\le t\le1).
$$
The first four derivatives of $S(v+th)$ are $\beta^{k-1}$ times the order-$k$ cumulants of $h_j$ under weights proportional to $e^{\beta(v_j+th_j)}$, so their magnitudes are at most $C_k\beta^{k-1}\|h\|_\infty^k$. The logistic derivatives of orders one through four are bounded by constants times its value. This proves the first inequality by the chain rule since $\tau\le\beta$. The second follows from the Lipschitz bound for $\log F_u$. For either kind of summand $h$,
$$
 \mathbf E[\|h\|_\infty^4 e^{\tau\|h\|_\infty}]=O_T(N^{-2})
$$
by boundedness of $f$ and the Gaussian maximum estimate, since $\tau/\sqrt N\to0$. Conditional on the remaining sum $v$, Taylor expansion through degree three has identical expected terms for both choices by symmetry and covariance matching. The two remainders cost $O_T(\tau\beta^3/N^2)F_u(v)$, and each expectation is at least $(1-o(1))F_u(v)$. This proves the relative claim. The total relative error tends to zero since $\tau\beta^3/N=z^4 L^3 K^7/N$.

Thus $\mathbf E F_u(B)\sim H_T(z)$ for every indicated threshold. Put $w=1/(z\sqrt K)$. On $\max v_j\ge u$, $F_{u-w}(v)\ge1-o(1)$. On $\max v_j<u$, $F_{u+w}(v)\le 2\exp(-\tau w+O_T(\tau L/\beta))F_u(v)=o(1)F_u(v)$. The corresponding expectation bounds prove (1).

## Restoring the pair terms

At any one grid time let $\mathbf P_z$ be the product tilt with density $e^{zB}/\mathbf E e^{zB}$. By symmetry and the $O(N^{-1/2})$ bounds on the summands of $B$,
$$
                 \log\mathbf E e^{zB}=z^2/2+O(z^4/N)=z^2/2+o(1).
$$
Under this tilt, the pair remainder $D_N=I-\mu_N-A_N$ satisfies
$$
                  \mathbf E_z\exp(c|D_N|/(Nz))\le C.                 \tag{2}
$$
To verify this, the density of each coordinate with respect to its original law is $1+\ell_i+O(z^2/N)$ uniformly, with $\ell_i=z(N+1-2i)f/s$ odd and $O(z/\sqrt N)$. The kernel $h$ in the central proof has zero marginal means under the original laws, and $h(-x,-y)=-h(x,y)$ off the diagonal. Thus the tilted expectation of each kernel is $O((z/\sqrt N)^3)$, since the term with $\ell_i\ell_j$ vanishes as well. The total mean is $O(z^3\sqrt N)=o(Nz)$. Subtract that mean and decompose the sum under the tilted product law into its one-coordinate projections and the remaining degenerate pair sum. Each single-coordinate term is bounded by $Cz\sqrt N$ since integrating one kernel against a tilted marginal changes its mean uniformly by $O(z/\sqrt N)$. Their sum has bounded exponential moments on scale $Nz$ by independence and Hoeffding's lemma. The remaining kernels are uniformly bounded and degenerate in both variables, so the moment expansion in [the lower-side proof, §1](hard.md) gives bounded exponential moments on scale $N$ even with these different marginal laws. Cauchy–Schwarz proves (2).

Set $x=C_0NzL$ with $C_0$ sufficiently large. Then $zx/s=o(1)$. Write $u_0=z\sigma_N/s$. The original probability at one grid time of
$$
       |D_N|>x,\qquad B\ge u_0-|D_N|/s
$$
is at most
$$
 e^{-z^2/2+o(1)}\mathbf E_z[e^{z|D_N|/s}\mathbf1_{|D_N|>x}]
               \le C e^{-z^2/2-c C_0 L/2}
$$
by (2), since $z/s=o(1/(Nz))$. The union over grid times costs $o(H_T(z))$. Outside this exception the grid hit of $I\ge m$ lies between the grid hits of $B$ at $u_0+x/s$ and $u_0-x/s$. Both levels equal $z+o(1/z)$, proving the desired equivalent on the grid.

## Between grid points

In each interval form the graph of pairs having a tie, and write $r$ for its maximum matching size. As in [the logarithmic estimate](upper.md), $\Pr(r\ge j)\le(C N^{-4})^j$ and at most $N^{2r}$ distinct strict rankings can occur there. By exchangeability the probability of seeing a ranking with at least $m$ inversions in a cell with $r\ge10$ is at most
$$
                p_N\mathbf E[N^{2r}\mathbf1_{r\ge10}]=O(p_N N^{-20}),
$$
where $p_N$ is the fixed-time probability. This uses invariance of $r$ under relabeling. Since $p_N$ is bounded by the grid hit probability, these events together cost $o(H_T(z))$. Strict rankings suffice almost surely by the tie argument of the central proof. For $r<10$ the oscillation of $I$ in the interval is at most $20N$, so it suffices to lower the grid threshold by $20N$, a normalized shift $o(1/z)$. The grid equivalent still holds and proves the result.
