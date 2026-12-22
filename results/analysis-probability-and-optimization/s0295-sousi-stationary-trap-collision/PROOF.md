# Two walks collide before a stationary trap with universally positive probability

Research draft, 19 December 2026. **Literal scope:** a positive uniform lower bound, answering Perla Sousi's [Warwick 2015 Question 9, pp. 5–6](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/random/Openprobs.pdf#page=5), and the expressly stated weaker problem after Conjecture 1.6 of Addario-Berry, Oliveira, Peres and Sousi, [*Random walks colliding before getting trapped*, EJP 2016, DOI 10.1214/16-EJP4414, p. 3](https://www.problab.ca/louigi/papers/vampire.pdf#page=3). Their earlier [arXiv version, p. 3](https://arxiv.org/pdf/1506.07845#page=3) numbers it Conjecture 1.5. We do **not** prove the sharp conjectural bound $1/3$. The published Theorem 1.2 gives $1/4$ under transitivity; the paper's Section 3 already uses diagonal occupation and reversal for Theorem 1.3. The new ingredient here is an annealed-to-uniform resolvent bound for a stationary *fixed* target, followed by restricting collision occupation to a set with controlled diagonal resolvent. No moving-trap claim is made.

## 1. Statement

Let $P$ be any finite irreducible reversible transition matrix with invariant law $\pi$. Let $X,Y$ be independent continuous-time walks with generators $v_X(P-I)$ and $v_Y(P-I)$, respectively, and stationary independent starts. Independently sample $Z\sim\pi$ and keep it fixed. Put
\[
M=\inf\{t\ge0:X_t=Y_t\},\qquad B=\inf\{t\ge0:X_t=Z\text{ or }Y_t=Z\}.
\]
For any $v_X,v_Y\ge0$ with $v_X+v_Y>0$,
\[
\boxed{\Pr(M\le B)\ \ge\ c_*:=4/3125.}\tag{1}
\]
On a finite connected simple graph with at least two vertices this same bound holds for $\Pr(M<B)$. More generally the latter probability is at least $c_*(1-\max_x\pi(x))$ on any such chain; the dependence on the largest atom cannot be altogether discarded for the strict inequality.

## 2. A random stationary target, from any deterministic starting state

Write $p_t=e^{t(P-I)}$ and $R_\lambda(x,z)=\int_0^\infty e^{-\lambda t}p_t(x,z)\,dt$. For the rate-one walk $W$, put $H_z=\inf\{t\ge0:W_t=z\}$, $q_z(x)=\mathbb E_x e^{-\lambda H_z}$, $a_z=\mathbb E_\pi e^{-\lambda H_z}$ and $h=\sum_z\pi(z)a_z$. The strong Markov property at $H_z$ and stationarity give
\[
R_\lambda(x,z)=q_z(x)R_\lambda(z,z),\qquad
a_z=\frac{\pi(z)}{\lambda R_\lambda(z,z)}.
\tag{2}
\]
Let $U_\lambda=\lambda R_\lambda$, a stochastic matrix. For each fixed starting state $x$ and each $z$,
\[
\pi(z)q_z(x)=U_\lambda(x,z)a_z\le\pi(z).
\]
Bounding this common value by the geometric mean of its two upper bounds and applying Cauchy–Schwarz gives
\[
\sup_x\sum_z\pi(z)\mathbb E_x e^{-\lambda H_z}
\ \le\ \sup_x\sum_z\sqrt{U_\lambda(x,z)\pi(z)a_z}
\ \le\sqrt h. \tag{3}
\]
This estimate itself needs no reversibility. It also bounds the same quantity with the rate-one walk replaced by any speed $v\in[0,1]$: deterministic time change increases hitting times, with the time-zero hitting convention unchanged. Equivalently, for a rate-$\lambda$ independent exponential deadline, the probability of hitting a stationary random target by the deadline is at most $\sqrt h$, uniformly in the starting state.

## 3. Successful collision occupation

By common deterministic time rescaling assume $v_X+v_Y=1$. Fix $h_0=4/25$. If $\sum_x\pi(x)^2\ge h_0$, the non-strict claim follows already from $\{X_0=Y_0\}$. In the strict version the time-zero winning probability is exactly $\sum_x\pi(x)^2(1-\pi(x))$, hence at least $h_0(1-\max\pi)$. On a connected simple graph each degree is at most the number of edges, so $\max\pi\le1/2$ and this is at least $h_0/2>c_*$.

Otherwise take $\lambda>0$ so that $h=h_0$. Indeed the Laplace transforms in (2) are continuous as functions of $\lambda>0$, tend to 1 as $\lambda\downarrow0$ by finite-chain irreducibility, and tend to $\pi(z)$ as $\lambda\uparrow\infty$ since the continuous-time walk does not reach a different state at time zero. Set $G=\{x:a_x\ge h/2\}$, so $\pi(G)\ge h/2$ because $a_x\le 1$. Let $E$ be an independent exponential time of parameter $\lambda$. Define
\[
O=\int_0^{E\wedge B}
\frac{\mathbf 1_{\{X_t=Y_t\in G\}}}{\pi(X_t)}\,dt .
\]
For deterministic $t$, condition on $Z=z$ and reverse both stationary paths on $[0,t]$. Avoidance of $z$ is invariant under reversal; the two reversed paths, conditional on their common start $x$, are independent, with their original speeds. Thus
\[
\mathbb E O=\sum_{x\in G}\pi(x)\int_0^\infty e^{-\lambda t}
 \sum_z\pi(z)
 \Pr_x(H_z^{(v_X)}>t)\Pr_x(H_z^{(v_Y)}>t)\,dt
\ \ge\ \frac{\pi(G)}{\lambda}(1-2\sqrt h).
\tag{4}
\]
For the last inequality, apply $(1-u)(1-w)\ge1-u-w$, and use
$\int_0^\infty e^{-\lambda t}\Pr_x(H_z^{(v)}\le t)\,dt
=\lambda^{-1}\mathbb E_x e^{-\lambda H_z^{(v)}}$ and (3). The reversal identity can equivalently be obtained from the two reversible semigroups killed on hitting $z$, with initial restrictions of $\pi$, so the endpoint convention of the time-reversed jump process causes no ambiguity.

Let $S=\inf\{t\ge0:X_t=Y_t\in G\}$, independent of $E$ and a stopping time for the two walks (one may also reveal $Z$ at time zero). The integral is zero unless $S<B\wedge E$. On that event the strong Markov property and the memoryless deadline give an upper bound on the conditional expected remaining occupation by dropping both the trap and the restriction to $G$. Starting together at $x\in G$, this unrestricted expectation is
\[
\begin{aligned}
\int_0^\infty e^{-\lambda t}
\sum_y\frac{p_{v_Xt}(x,y)p_{v_Yt}(x,y)}{\pi(y)}\,dt
&=\frac{R_\lambda(x,x)}{\pi(x)}
=\frac{1}{\lambda a_x}
\le\frac{2}{\lambda h}.
\end{aligned}
\tag{5}
\]
Here detailed balance in one factor and the semigroup law give $p_{(v_X+v_Y)t}(x,x)/\pi(x)$, valid also if one speed is zero. More formally, one can integrate out the deadline before stopping and bound the expected integral from $S$ by $e^{-\lambda S}\mathbf1_{\{S<B\}}/(\lambda a_{X_S})$, interpreted as zero when $S=\infty$. From (4) and (5),
\[
\Pr(M<B)\ \ge\ \Pr(S<B\wedge E)
\ \ge\ (1-2\sqrt h)\frac{h\,\pi(G)}2
\ \ge\ \frac{(1-2\sqrt h)h^2}{4}
=\frac4{3125}.
\]
Together with the initial-collision case this proves (1), the strict simple-graph claim, and the general strict bound. For the caveat on a large atom, take any two-state irreducible reversible chain with stationary probabilities $(1-\varepsilon,\varepsilon)$: the strict event is impossible when all three initial states coincide, an event of probability tending to one.
