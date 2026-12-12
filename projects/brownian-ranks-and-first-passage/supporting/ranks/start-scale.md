# The time scale for arbitrary nonnegative starts

In the [orthant problem](orthant.md) write $y_i=x_i/\sigma_i\ge0$, $W=\sum_i y_i>0$ and $\beta=\beta_1(N)$. Here is a refinement uniform in all these starts and $t\ge0$ as $N\to\infty$.
$$
 \boxed{\displaystyle
 \Pr_x(\tau_N>t)=(1+t/W^2)^{-\beta}\,[1+O(\beta)].}
$$
In particular the fixed-dimensional tail coefficient satisfies $V_N(y)=W^{2\beta}(1+O(\beta))$. With $M=\max_i y_i$ this reads
$$
 V_N(y)/M^{2\beta}=1+2\beta\log(W/M)+O(\beta).
$$
The logarithmic correction can therefore range from zero to $2\beta\log N$, up to an additive $O(\beta)$. We use $\beta\sim K(1)N^2 2^{-N}$ from [the lower tail](../../p10d-orthant-hitting.md), which also implies $\beta_1(N-1)=O(\beta)$.

## Before the time scale

On a physical interval $[s,s e^{1/N^2}]$, a particular coordinate goes below zero with probability
$$
 F(y_i/\sqrt{s}),\quad
 F(b)=\mathbf E\Phi(-b+\delta |G|),\qquad \delta=\sqrt{e^{1/N^2}-1},
$$
where $G$ is standard normal. This follows by reflection and independence of the increments from the position at $s$. For independent standard normals $Z,G$, we have $F(b)=2\Pr(G\ge0,Z+b\le\delta G)$. By Prékopa's theorem $F$ is log-concave since these are joint linear inequalities. Now $F(0)\le1/2+C/N$ and $F'(0)=-\mathbf E\varphi(\delta|G|)\le-c_0<0$, using the normal density $\varphi$. Thus $F(b)\le (1/2+C/N)e^{-c b}$ for all $b\ge0$.

For an orthant visit every coordinate must visit the negative half-line during the interval. Independence bounds this probability by $C2^{-N}\exp(-c W/\sqrt{s})$. Cover each interval $[W^2 e^{-j-1},W^2 e^{-j}]$, $j\ge0$, by $N^2$ such intervals. Summing the convergent series in $j$ gives failure probability $O(N^2 2^{-N})=O(\beta)$ through $W^2$. This proves the assertion up to that time.

## A comparison of tilted and stationary survival

For $t>W^2$ write $T=\log(t/W^2)$. In the logarithmic clock the process started at physical time $W^2$ and divided then by $W$ has the free Ornstein–Uhlenbeck transition law. Without conditioning on earlier survival its initial density relative to standard Gaussian $\mu$ is $g_a(z)=\exp(a\cdot z-|a|^2/2)$ with $a=y/W$. Use $P_v,K_v$ for the free and killed semigroups and $Q(v)=\langle1,K_v1\rangle$. By [the transfer comparison](../../p10c-rank-persistence.md#1-a-dimension-free-transfer),
$$
 e^{-\beta(v+4)}\le Q(v)\le e^{-\beta v},
 \qquad \|K_v1-Q(v)\|_2^2\le 8\beta e^{-2\beta v}.
$$

For any $a\ge0$ with $A=\sum a_i\le1$ let $D(a,T)=\langle g_a-1,K_T1\rangle$. Under the stationary law let $E$ denote an orthant visit by time one. We have
$$
 \mathbf E[(g_a(X(0))-1)^2\mathbf1_E]\le C A^2\beta.
$$
Indeed, for $A>0$, bound the absolute log density by $\sum a_i(|X_i(0)|+1)$ and apply Jensen with weights $a_i/A$ to $u^2 e^{2u}$ on the positive half-line. This bounds the squared difference by $A\sum_i a_i (|X_i(0)|+1)^2e^{2(|X_i(0)|+1)}$. In each summand relax $E$ to a hit by the other $N-1$ coordinates alone, independent of the displayed variable and of probability $O(\beta)$ by the transfer comparison. This proves the bound, including the trivial $A=0$ case.

For $T\ge1$ reversibility and the free evolution of a Gaussian translate give
$$
 D(a,T)=D(e^{-1/2}a,T-1)-\langle g_a-1,(P_1-K_1)K_{T-1}1\rangle .
$$
The last term in absolute value is $O(A\beta e^{-\beta(T-1)})$. Indeed it is an expectation with the extra indicator of $E$. Subtract the constant $Q(T-1)$ from the future factor and use Cauchy–Schwarz with the two squared bounds above. For the constant contribution use the same inequality and $\Pr(E)=O(\beta)$. When $0\le T<1$ the mean-zero property of $g_a-1$ gives $|D(a,T)|\le C A\beta$ directly by looking at a visit by time $T$. Iteration gives $|D(a,T)|\le C A\beta e^{-\beta T}$ by geometric summation since $\beta\to0$.

Ignoring survival before $W^2$ therefore bounds our probability from above by $e^{-\beta T}(1+O(\beta))$. For the reverse bound the events of survival before and after $W^2$ are positively associated by independent Brownian increments on finite grids and passage to dense grids. The second probability alone is at least $Q(T)$ by monotonicity in the starting shifts. The first is $1-O(\beta)$ by the early estimate. Finally $|\log(1+t/W^2)-T|\le\log 2$, as required.

See [the direction-dependent formula](direction.md) for a relative $o(\beta)$ remainder.
