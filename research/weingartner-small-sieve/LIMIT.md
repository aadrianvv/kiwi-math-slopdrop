# The limiting constant in the unrestricted small sieve

Research draft, 14 December 2026. This proof uses the [small-divisor cutoff lemma](CUTOFF.md) as a separate input. We characterize a constant by a convergent variational formula, not a closed form.

Let \(H(x,z)\) be the minimum number of positive integers through \(x\) divisible by none of the members of \(S\subseteq[2,x]\cap\mathbb Z\) under the constraint \(\sum_{s\in S}1/s\le z\). In particular \(H(x)=H(x,1)\). Write \(L=\log x,\ N=x/L\).

**Theorem.** There is a positive, convex, nonincreasing, \(1\)-Lipschitz function \(C\) on \(\mathbb R\) such that for every fixed real \(\mu\),
\[
 H(x,1+\mu/L)=(C(\mu)+o(1))N .                                         \tag{1}
\]
The convergence after division by \(N\) is uniform on compact \(\mu\)-intervals. The formula below determines \(C\) by convergent sums and integrals of finite optimization problems. In particular \(H(x)\sim C(0)x/\log x\). The [four-layer construction](FOUR-LAYERS.md) gives \(C(0)<0.810\), in contrast to the proposed \(ae^{-\delta}>0.87799\).

For the small sieve of Erdős and Ruzsa, [Weingartner, *The Schinzel–Szekeres function*, §1.3](https://arxiv.org/pdf/2310.13038v2#page=3), gives the history, including the order \(x/\log x\) for \(H(x)\) from Ruzsa's lower and Saias's upper bounds. His Theorems 4 and 5 give asymptotics under a special-family restriction at unit and nearby budgets, and Theorem 5 gives two-sided orders for \(1\le z\le Z\) with \(Z>1\) fixed. His Question 2 concerns the leading constant at \(z=1\) without this restriction. Our result treats all sets in (1), not an asymptotic throughout the fixed \(z>1\) regime.

## 1. Formula

Use \(F,\mathcal A,\mathcal B,P^-,P^+\) from the cutoff lemma:
\(F(1)=1,\ F(n)=\max_{d\mid n,\,d>1}dP^-(d)\) otherwise;
\(\mathcal A(x)=\{n:F(n)\le x\}\);
\(\mathcal B(x)\) consists of the divisibility-minimal violations \(F(n)>x\) through \(x\). Here \(P^-(1)=\infty,\ P^+(1)=1\). We shall use the following constants of Weingartner (Theorems 1, 2 and 8):
\[
 \#\mathcal A(x)\sim aN,\qquad
 x\sum_{b\in\mathcal B(x)}1/b=x-(\delta+o(1))N,
\]
\[
 D_{\rm W}(X,y,z):=\#\{r\le X:F(r)\le yr,\ P^-(r)>z\}
    =(c_{y,z}+o(1))X/\log X
\]
for fixed \(y\ge z\ge 3/2\). We set \(c_{y,z}=0\) for \(y<z\). Recall also [Theorem 8, (14), (19)](https://arxiv.org/pdf/2310.13038v2#page=6):
\[
 D_{\rm W}(X,y,z)\ll 1+\pi(y,z)+\frac{c_{y,z}X}{\log(Xy)},\qquad
 c_{y,z}\ll(\Pi(z)-\Pi(y))\log y,\qquad X\ge y\ge z\ge 3/2,               \tag{2}
\]
where \(\Pi(z)=\prod_{p\le z}(1-1/p)\), \(\pi(y,z)=\pi(y)-\pi(z)\).

Fix a sufficiently large integer \(K\). For \(t\ge1\) use these two finite models:
* Model A, \(t\ge K\):
\[
 M=\{m:t/K<m\le t,\ P^+(m)\le K\},\qquad B=\mathcal B(t)\cap M.
\]
* Model B, \(1\le t<\infty\): \(M=\{1,\ldots,\lfloor t\rfloor\}\), \(B=\{1\}\).

For any \(E\subseteq M\), let \(u_M(E)\) count those \(m\in M\) divisible by no member of \(E\). Define the cost and survival increments
\[
 d(E)=t\left(\sum_{e\in E}1/e-\sum_{e\in B}1/e\right),\qquad
 h(E)=u_M(E)-u_M(B).
\]
For \(0\le\lambda\le1\), let \(f_A(t,\lambda)\) and \(f_B(t,\lambda)\) denote the respective minima of \(h(E)+\lambda d(E)\) over these subsets, with dependence on \(K\) suppressed. Put
\[
\begin{split}
 C_K(\mu)=\max_{0\le\lambda\le1}\Bigg\{&
 a-\lambda(\delta+\mu)
 +\int_K^\infty f_A(t,\lambda)c_{t,K}\frac{dt}{t^2}\\
 &+\int_1^\infty f_B(t,\lambda)
  \left(1+\sum_{\substack{q>\max(K,t)\\q\ {\rm prime}}}\frac{c_{qt,q-1}}q\right)\frac{dt}{t^2}
 \Bigg\}.
\end{split}                                                               \tag{3}
\]
Then
\[
 C(\mu)=\lim_{K\to\infty}C_K(\mu),\quad
 0\le C_K(\mu)-C(\mu)\ll_\mu(\log K)^{-1/5}.                              \tag{4}
\]
We first prove that \(C_K\) describes the finite-cutoff problem.

## 2. Components and the cost of the small blocks

Require that no selected element of \(\mathcal A(x)\) be \(\le x/K\), and call the minimum \(H_K\), with the same budget. Take \(x>K\). Our baseline selects \(\mathcal B(x)\). The multiples of distinct \(b\in\mathcal B(x)\) through \(x\) are disjoint, and together with \(\mathcal A(x)\) partition \([1,x]\cap\mathbb Z\), by the argument in §4 of the cutoff lemma.

Call a block of multiples of \(b\) **small-rooted** if \(b\le x/K\). Then
\(P^-(b)>x/b\ge K\). No allowed selection from outside this block can meet it: any selected divisor \(s\) of \(n=bm\le x\) with \(s>x/K\) has \(n/s<K\), whence \(b\mid s\); a smaller selected divisor must be outside \(\mathcal A(x)\) and in the same block by disjointness. Every multiple of a block member through \(x\) is in that block.

All other integers \(\le x/K\) belong to \(\mathcal A(x)\) and are necessarily unsieved. The remaining integers \(n>x/K\) and their possible selected divisors, all outside the small-rooted blocks, split according to the part \(r\) of \(n\) supported on primes \(>K\). Indeed any relevant divisibility has quotient \(<K\). Write \(n=rm,\ t=x/r\).
* If \(F(r)\le x\), then \(t\ge K\) (also for \(r=1\)). No such \(n\) is in a small-rooted block since its root would divide \(r\). The possible \(m\)'s are precisely model A. We have \(F(rm)=\max(F(r),r F(m))\): split each divisor into rough and smooth parts, and for a nontrivial smooth part one can use the full factor \(r\) without changing its least prime. This identity also holds at \(m=1\). The baseline in the component is therefore exactly \(B=\mathcal B(t)\cap M\): a violating \(m\) has \(F(m)>t\), and any violating divisor of \(rm\) contains a primitive violating divisor \(b>x/K\), so that \(b\) has the same rough part \(r\). Conversely a proper violating divisor of \(m\) gives one of \(rm\).
* Otherwise, \(r\) contains a primitive violating divisor \(b\). It must exceed \(x/K\), outside the small-rooted blocks. Since \(r/b<K\) and is supported on primes \(>K\), \(r=b\). Thus each such component is precisely a rough \(b\in\mathcal B(x)\), \(b>x/K\), with model B and the indicated baseline.

We shall **also** include the small-rooted blocks as model B, thus using a model B component for every \(b\in\mathcal B(x)\) with \(P^-(b)>K\). For a small-rooted block set \(t=x/b\); all \(bm\), \(1\le m\le t\), form one such component independently, regardless of their individual rough parts. This follows from block isolation above, not from a quotient cutoff on the \(m\)'s.

Within each component any subset \(E\subseteq M\) can be selected, meaning the integers \(re\) in model A or \(be\) in model B for \(e\in E\). The increments are exactly \(d(E)\) in cost units \(x\sum1/s\) and \(h(E)\) in unsieved count. For fixed \(R>K\), keep all model A components, and only model B components with \(t<R\). Let \(V_{x,R}\) be the set of possible pairs \((d,h)\) of **summed** increments divided by \(N\) across the kept components. Define
\[
 a_x=\#\mathcal A(x)/N,\qquad \delta_x=(x-x\sum_{b\in\mathcal B(x)}1/b)/N,\qquad
 G_{x,R}=a_x+\min_{(d,h)\in V_{x,R}}\left[h+(d-\delta_x-\mu)_+\right].
\]
We claim
\[
 G_{x,R}-O_\mu((\log R)/R)\ \le\ \frac{H_K(x,1+\mu/L)}N
 \ \le\ G_{x,R}+o(1)                                                     \tag{5}
\]
for \(R\) sufficiently large, \(x\) sufficiently large depending on \(K,R,\mu\).

For the upper bound, use the minimizing kept selections and baseline roots in all omitted model B blocks, thus spending an excess of \(N(d-\delta_x-\mu)_+\) above budget if positive. This excess is \(O_\mu(N)\) since the objective is bounded by using the baseline everywhere and the actual unsieved count before repair is nonnegative. The omitted roots have total cost \((1+o(1))x\): the total baseline cost is asymptotic to \(x\), and the cost of roots \(b>x/R\) is \(O_R(N)\) by the fixed-range counts proved below (or the same counts with cutoff \(2\) for rough roots, and the finitely many smaller least primes handled by (2)). Each omitted root costs \(x/b<\sqrt x\) since \(bP^-(b)>x\). Delete these roots one at a time until the excess is met, overshooting by at most \(\sqrt x=o(N)\). A deleted block exposes \(\lfloor x/b\rfloor\le x/b\) integers; no kept selection meets it. This also gives \(H_K\ll_\mu N\) for **every** fixed \(\mu\), by starting with the baseline, including when \(\mu\le-\delta\).

For the lower bound, take an optimizer and consider an omitted model B block, \(T=x/b\ge R\). If its selected multiples \(bj\) cost \(T\sum1/j\), resetting to \(\{b\}\) costs an extra \(T(1-\sum1/j)\), at most the old unsieved count \(U_b\) plus \(1\) by the union bound through \(\lfloor T\rfloor\). When this increase is positive, \(j=1\) was absent and \(\sum1/j<1\), so Ruzsa's unit-budget lower bound, quoted in Weingartner §1.3, gives \(U_b\gg T/\log T\). Thus the increase is at most \((1+O((\log R)/R))U_b\), also true for nonpositive changes. After resetting all omitted blocks, the budget excess in the definition of \(G_{x,R}\) is at most this summed cost increase in positive part, divided by \(N\), and the unsieved count has decreased by the sum of the \(U_b\). Using \(H_K\ll_\mu N\) proves (5).

## 3. The component counts

Each component contributes one point \(t\) to its model's counting measure. Normalized by \(N\), the model A measure on compact intervals converges to \(c_{t,K}\,dt/t^2\), and the model B measure to
\[
 \left(1+\sum_{\substack{q>\max(K,t)\\q\ {\rm prime}}}\frac{c_{qt,q-1}}q\right)\frac{dt}{t^2}.
                                                                            \tag{6}
\]
Convergence here includes counts in each fixed interval, with either endpoint convention.

For A, on \(u\le x/r<v\) sandwich \(F(r)\le x\) between \(F(r)\le u r\) and \(F(r)\le v r\), keeping \(P^-(r)>K\). Apply the fixed-parameter asymptotics for \(D_{\rm W}\) by subtraction. Upper and lower limits are bounded by \(c_{v,K}(1/u-1/v)\) and \(c_{u,K}(1/u-1/v)\), respectively. Subdivision gives the integral since the coefficients are nondecreasing and bounded on compact intervals by their definition. Endpoints cost at most one integer.

For B, prime roots give \(dt/t^2\) by the prime number theorem. Write a composite root uniquely as \(b=qv\), \(q=P^-(b)>K,\ v>1,\ P^-(v)\ge q\). Its exact conditions at \(t=x/b\) are
\[
 q>t,\qquad F(v)\le x .
\]
Indeed these are necessary. Conversely a proper divisor \(e\) of \(b\) not dividing \(v\) has \(P^-(e)=q\) and \(e\le v\), so \(eP^-(e)\le b\le x\); divisors of \(v\) already meet the threshold. Thus \(b\) is primitive. For fixed \(q\), the same sandwich in \(v\), now with \(F(v)\le qt v\) and \(P^-(v)>q-1\), gives the \(q\) term of (6) on \(t<q\).

The prime sum has a uniform tail on \(1\le t\le R\). For \(q\le\sqrt{x/R}\) bound the count by \(D_{\rm W}(x/q,Rq,q-1)\). By Theorem 8, (17),
\[
 c_{qt,q-1}\ll\frac{1+\log t}{\log q}\qquad(q>2,\ t\ge1),               \tag{7}
\]
using the bounded error there and Mertens' estimate. In (2), the sum of \(1+\pi(Rq,q-1)\) over \(q\le\sqrt{x/R}\) is \(O_R(x/L^2)\), by bounding both prime counts through a constant multiple of \(\sqrt x\). The remaining bound for the tail \(q>Q\) is
\[
 \ll_R N\sum_{q>Q\ {\rm prime}}\frac1{q\log q}\ll_R N/\log Q.
\]
When \(\sqrt{x/R}<q\le\sqrt x\), \(v\le\sqrt{Rx}\) with \(P^-(v)\ge q\) must itself be prime for sufficiently large \(x\); there are \(O_R(x/L^2)\) such pairs. Larger \(q\) cannot occur. This proves (6), and the same argument with \(K=2\) gives the root bound used in (5) after including \(q=2\) separately via \(D_{\rm W}(x/2,2R,3/2)\).

We record the needed integrability. In model B,
\[
 -1\le f_B(t,\lambda)\le0.
\]
Indeed \(E=B\) is available; when \(d(E)\ge0\) the objective is nonnegative, and otherwise \(h(E)+\lambda d(E)\ge h(E)+d(E)\ge-1\) by the union bound and \(\lfloor t\rfloor\ge t-1\). By (7) and \(\sum_{q>t}1/(q\log q)\ll1/\log t\) for primes and \(t\ge2\), the parenthesis of (6) is bounded. In particular the integral beyond \(R\) is uniformly \(O(1/R)\).

In model A the norm \(|d|+|h|\) of each local increment is \(O_K(\#M)\) since \(t/m<K\); moreover
\(\#M\le t^{1/2}\prod_{p\le K}(1-p^{-1/2})^{-1}\).
The count of possible \(r\) with \(T\le x/r<2T\) and \(F(r)\le x\) is
\[
 \ll N\log(2T)/T\qquad(1\le T\le x).
\]
For \(T\le x^{1/3}\) use (2) with \(X=x/T,y=2T,z=3/2\), absorbing the term \(1+2T\); otherwise use \(x/T\). Hence the sum of the model A increment bounds divided by \(N\) is \(O_K(1)\), with a uniformly vanishing tail by dyadic summation. The same holds in the integral since \(c_{t,K}\ll\log(2t)\).

## 4. Optimization and removal of the cutoff

For fixed \(K,R\), using the convex hull of \(V_{x,R}\) changes \(G_{x,R}\) by \(o(1)\). Indeed the convex hull of a sum of finite sets is the sum of their convex hulls, by taking product weights. Choose independent random local selections with means giving a desired point in this hull. Before normalization the coordinate bounds per component have maximum \(O_{K,R}(\sqrt x)=o(N)\), and sum \(O_{K,R}(N)\) by §3. Thus each summed variance is \(o(N^2)\), and some actual selections approximate both normalized target coordinates to \(o(1)\). The objective in (5) is Lipschitz in these coordinates.

Write the positive part as a maximum of \(\lambda(d-\delta_x-\mu)\) over \(0\le\lambda\le1\). Finite minimax (the two columns are \(\lambda=0,1\), mixing gives the interval) on the convexified problem yields
\[
 G_{x,R}=\max_{0\le\lambda\le1}
 \left\{a_x-\lambda(\delta_x+\mu)
 +\frac1N\sum_{\text{kept components}} f_{\rm model}(t,\lambda)\right\}+o(1).
\]
Indeed at fixed \(\lambda\) the minimum separates component by component. For fixed \(\lambda\) on compact \(t\)-intervals the integrands are bounded and piecewise continuous with finitely many breakpoints, since \(M,B\) change only at finitely many thresholds there and each objective is affine in \(t\) between thresholds. Thus §3 gives convergence, with the A tail controlled as shown there. It is uniform in \(\lambda\) by a finite mesh and the uniform bound on the normalized sum of local Lipschitz constants from the cost bounds. Taking \(x\to\infty\) gives (3) with the B integral cut at \(R\). By (5), sending \(R\to\infty\) proves
\[
 \lim_{x\to\infty}H_K(x,1+\mu/L)/N=C_K(\mu).
\]

Finally an unrestricted optimizer has \(U=H(x,1+\mu/L)\ll_\mu N\) by the baseline repair, and
\[
 W=\sum_{s\in S}\lfloor x/s\rfloor-\lfloor x\rfloor+U
    \le \mu N+U+1\ll_\mu N.
\]
Apply the cutoff lemma with \(J_0=\log K\). It gives
\[
 H(x,1+\mu/L)\le H_K(x,1+\mu/L)
 \le H(x,1+\mu/L)+O_\mu(N(\log K)^{-1/5}).
\]
The fixed-\(K\) limits decrease with \(K\) by the inclusion of admissible families. This proves (1) and (4). Positivity for \(\mu\le0\) follows from Ruzsa's unit-budget lower bound and monotonicity. For \(\mu>0\), Weingartner's Theorem 5 gives \(H(x,z)\gg x^{\exp(1-z)}/L\) uniformly on \(1\le z\le2\), which at \(z=1+\mu/L\) is \(\gg_\mu N\). No restricted-family asymptotic is used at or below \(-\delta\).

Formula (3) is a maximum of affine functions with slopes in \([-1,0]\), so convexity, monotonicity and the Lipschitz bound pass to the limit. The original normalized minima are nonincreasing in \(\mu\); a fixed finite mesh and continuity of the limit therefore give uniform convergence on compact intervals.
