# When every initial type of a dusty Fleming–Viot process acquires mass

Research manuscript, 18 December 2026. Independently checked within the project; not externally refereed. The criterion below answers the first assertion of Labbé's Conjecture 1.12 in the entire regime in which it is formulated. The second assertion, concerning an infinite sequence of Eves in the divergent case, is not decided here.

## 1. Exact scope and result

Let $\Lambda$ be a finite nonzero measure on $(0,1)$, and let $\nu(du)=u^{-2}\Lambda(du)$. Assume we are in the infinite-with-dust regime:
$$
\nu((0,1))=\infty,\qquad \int_{(0,1)}u\,\nu(du)<\infty .
$$
Use the standard, order-preserving infinite lookdown construction with i.i.d. continuous initial types, as in Labbé. Write $g(u)=-\log(1-u)$, and for $s>0$ put
$$
W(s)=\frac{s}{1+\int_{(1/2,1)}\min\{g(v),s\}\,\nu(dv)},\qquad
I=\int_{(0,1/2)}u W(\log(1/u))\,\nu(du).
\tag{1}
$$

**Theorem.** If $I=\infty$, almost surely every initial type attains positive asymptotic population frequency at a finite time. If $I<\infty$, each initial rank $n\ge2$ has strictly positive probability never to attain positive frequency; the probability that rank $n$ ever attains it tends to zero as $n\to\infty$. Almost surely infinitely many initial types never attain positive frequency. In particular the first assertion of the conjecture is false under its literal hypotheses.

**Primary question and closest prior.** C. Labbé, *From flows of $\Lambda$-Fleming–Viot processes to lookdown processes via flows of partitions*, EJP 19 (2014), paper 55, [final text pp. 5–7, 25–29](https://arxiv.org/pdf/1107.3419v4), Conjecture 1.12 (p. 7), asserts that if $\int u\log(1/u)\,\nu(du)=\infty$ in the infinite-with-dust regime, every initial type acquires positive frequency at some time, and separately asks about nonexistence of an infinite Eve sequence. Labbé's Lemma 4.6 gives the rank and parent clock, Proposition 4.7 and Remark 4.8 show unrepresented types when the last integral is finite. Gnedin–Iksanov–Marynych, [*On $\Lambda$-coalescents with dust component*](https://arxiv.org/abs/1102.1146), used the log-dust subordinator to study finite-sample backward coalescent absorption and collision counts; Hénard, [*The fixation line in the $\Lambda$-coalescent*](https://arxiv.org/abs/1307.0784), studied upward lines and coalescent hitting laws. The conclusion here is a forward first-positive-frequency criterion, not a claim to introduce the subordinator or fixation-line representation. Targeted searches for Conjecture 1.12 and subsequent exact criteria or counterexamples found no match. The example below has no atom at $1$, which is excluded in the question.

## 2. One mark moves all existing ranks with a common logarithmic envelope

Events $(t,u)$ form a Poisson random measure of intensity $dt\,\nu(du)$ with independent Bernoulli-$u$ marks on all levels. The smallest marked level is the parent. The other marked levels are filled by its offspring. Old individuals are moved upward into the remaining slots without reordering, while the parent keeps its old level. For a single event, let $N_j$ denote the position of the $j$-th unmarked level. Let $\Phi(k)$ be the new rank of the old individual at rank $k$. If the parent is at level $\ge k$, then $\Phi(k)=k$; otherwise $\Phi(k)=N_{k-1}$. In particular
$$
k\le \Phi(k),\qquad N_{k-1}\le \Phi(k)\le N_k,\qquad k\ge2.
\tag{2}
$$
The old particle is always the lowest carrier of its original type: new offspring occur only above their parent, and existing particles keep their order even if of the same type. Write $L_t(n)$ for the rank of the original particle $n$, starting at $n$.

For a mark of size $u\le1/2$ define $J=\sup_{k\ge2}\log(\Phi(k)/k)$. We claim $\mathbb E_u J\le C u$. If $J>r>0$, there is an integer $k$ with $m=\Phi(k)>e^r k$. The first $m$ levels then contain exactly $S_m=m-k+1\ge2$ marks, because $m=N_{k-1}$. Thus $(S_m-1)/m> x=1-e^{-r}$. For each fixed $j=S_m\ge2$ this implies at least $j$ successes in the first $\lfloor(j-1)/x\rfloor$ Bernoulli trials. The elementary binomial upper bound $(e\,\mathbb E B/j)^j$ for $\mathbb P(B\ge j)$ gives
$$
\mathbb P_u(J>r)\le \sum_{j\ge2}(e u/x)^j\le 2(eu/x)^2
\quad\text{if }x\ge 2eu .
\tag{3}
$$
For $0<r\le1$, $x\ge r/2$ and integrating the minimum of $1$ and $C(u/r)^2$ costs $O(u)$. For large $r$ we have a second uniform bound: $\Phi(k)\le N_k$, so $\Phi(k)>e^r k$ requires fewer than $k$ unmarked levels in the first $\lfloor e^r k\rfloor$; their mean is at least $e^r k/3$ when $r$ is large, since $u\le1/2$. Chernoff and summation over $k\ge2$ give $\mathbb P_u(J>r)\le C\exp(-c e^r)$. For $r\ge1$, (3) is at most $C u^2$ when $u$ is sufficiently small. Taking the geometric mean of the two bounds in the large-$r$ range and using (3) on the intervening bounded range gives $O(u)$ after integration. For $u$ bounded below the uniform tail alone gives $O(u)$ with a larger constant.

For $u>1/2$ define $R=\sup_{k\ge2}|\log(\Phi(k)/k)-g(u)|$. We claim $\sup_{u>1/2}\mathbb E_u R<\infty$. Put $q=1-u$. The upper-deviation event for rank $k$ implies $N_k>k e^r/q$; the corresponding unmarked count has mean at least $k e^r/2$ for large $r$, giving summable bounds $\exp(-c k e^r)$. The lower-deviation event implies $N_{k-1}<k e^{-r}/q$, and hence at least $k-1$ unmarked slots by that cutoff. Their mean is at most $k e^{-r}$, whence the bound $(2e^{1-r})^{k-1}$. Summing over ranks yields integrable tails, uniformly in $q$.

Write
$$
S_t=\sum_{s\le t:\,u_s>1/2}g(u_s),\qquad Y_t=t+S_t .
$$
There are finitely many large marks in any compact time interval, each with $g(u)<\infty$. The sums of the small-mark envelopes $J$ and the large-mark errors $R$ have independent stationary increments and finite means on compact intervals, by the estimates just proved. Their almost-sure linear bounds follow from the ordinary strong law on unit intervals, with interpolation by monotonicity. The sums also ensure simultaneously all initial ranks remain finite at finite times: the logarithm of the rank in any finite truncation of the marks is bounded by $\log n+S_t+\sum J+\sum R$, uniformly as more marks are included. Each fixed finite prefix of levels only has finitely many effective updates on compact time intervals (a change there requires at least two marks in that prefix, of finite rate), which defines the consistent full lookdown. A lost original particle escaping arbitrarily high before time $t$ would contradict the uniform truncation bound. Thus we can sum the increments and obtain
$$
\left|\log(L_t(n)/n)-S_t\right|\le \sum_{s\le t:\,u_s\le1/2}J_s+\sum_{s\le t:\,u_s>1/2}R_s=O(t),
\tag{4}
$$
on one almost-sure event, simultaneously for every $n\ge2$ as $t\to\infty$. The eventual linear constant can be deterministic.

There is also a positive uniform lower linear bound. Choose $a>0$ with $\nu([a,1))>0$; that intensity is finite. For $u\ge a$ let $\eta=a/4$. At rank $k$ the expected number of unmarked levels among the first $\lceil(1+\eta)k\rceil$ is at most $(1-a/2)k+1$. For sufficiently large $k$, the probability of $k-1$ or more unmarked levels there is at most $\exp(-c_a k)$, by binomial domination by parameter $1-a$ and Chernoff. By (2) and the union bound over $k\ge K$, an event of size $u\ge a$ increases every rank $k\ge K$ by factor at least $1+\eta$ with probability at least $1/2$, uniformly in $u$, for a suitable finite $K$. An event of size at least $a$ with all first $K$ levels marked occurs at positive rate, and once one occurs it has put every original rank $n\ge2$ above $K$. All subsequent ranks are nondecreasing, and the events increasing all these levels have positive Poisson rate. Thus $\log(L_t(n)/n)\ge c_\nu t$ eventually on one pathwise event for all $n\ge2$. Finally the compound Poisson sum $S_t/t$ converges to $\int_{(1/2,1)}g\,d\nu$, including divergence to infinity by truncation when this mean is infinite. Combining with (4) gives deterministic $0<c_1<c_2<\infty$ such that
$$
c_1Y_t\le \log(L_t(n)/n)\le c_2Y_t
\quad\text{for all }n\ge2\text{ and all sufficiently large }t,\ \text{almost surely},
\tag{5}
$$
with a common random time. In the finite-mean case use $Y_t=O(t)$ and the positive linear bound, and in the infinite-mean case use $t=o(S_t)$ in (4).

## 3. Independent-increment occupation criterion

Let $U(b)=\int_0^\infty \mathbb P(Y_t\le b)\,dt$, $b>0$. The Laplace exponent is
$$
\phi(\lambda)=\lambda+\int_{(1/2,1)}(1-e^{-\lambda g(u)})\nu(du).
$$
The exponential Markov bound $\mathbb P(Y_t\le b)\le e\,e^{-t\phi(1/b)}$ gives $U(b)\le e/\phi(1/b)$. Conversely $\mathbb P(Y_t>b)\le (1-e^{-t\phi(1/b)})/(1-e^{-1})$ gives $U(b)\ge c/\phi(1/b)$ by integrating up to $c'/\phi(1/b)$. It follows that $U(b)\asymp W(b)$ uniformly in $b>0$. Also, for $\gamma\ge1$, $W(\gamma b)\le\gamma W(b)$ and $W(\gamma b)\ge W(b)$, by the two elementary inequalities for the truncated denominator in (1).

For any bounded nonnegative nonincreasing $f$, the pathwise integral $\int_0^\infty f(Y_t)dt$ is finite a.s. exactly when its mean is finite. For necessity set $Z_T=\int_0^T f(Y_t)dt$. Independent increments and monotonic $f$ yield
$$
\mathbb E[f(Y_t)f(Y_s)]\le \mathbb E f(Y_t)\,\mathbb E f(Y_{s-t}),\qquad s\ge t,
$$
and so $\mathbb E Z_T^2\le2(\mathbb E Z_T)^2$. If the mean diverges, Paley–Zygmund gives positive probability that the integral is infinite. This is a tail event: for any fixed $T_0$, put $\widetilde Y_t=Y_{T_0+t}-Y_{T_0}$. Its deterministic drift is $1$, so $\widetilde Y_{t+Y_{T_0}}\ge\widetilde Y_t+Y_{T_0}$, and monotonicity sandwiches the tail integral between the integrals of $f(\widetilde Y_{t+Y_{T_0}})$ and $f(\widetilde Y_t)$. They differ by a finite initial piece. Hence divergence is determined by the increments after every integer $T_0$ and has probability one. For a finite mean the converse is immediate.

The parent rate at rank $k$ is
$$
\kappa(k)=\int_{(0,1)}u(1-u)^{k-1}\nu(du).
$$
For any fixed $c>0$ and $k_c(y)=\max(2,\lfloor e^{c y}\rfloor)$, apply the occupation criterion to $f(y)=\kappa(k_c(y))$. For $u\le1/2$ write $b=\log(1/u)\ge\log 2$. On $y\le b/c$ the factor $(1-u)^{k_c(y)-1}$ is bounded below by a universal positive constant, giving time integral in mean at least a constant times $U(b/c)\asymp_c W(b)$. For the upper bound restrict first to $y<(b+2)/c$, costing at most $U((b+2)/c)\lesssim_c W(b)$. In each subsequent band $b+j\le cy<b+j+1$, $j\ge2$, use $k_c(y)-1\ge e^{cy}/2$ and bound the factor by $\exp(-e^j/2)$. The times in mean are bounded by $U((b+j+1)/c)\lesssim_c (1+j)W(b)$, summable with the stated exponential factor. For $u>1/2$ the integral in mean is bounded uniformly in $u$ by $\int_0^\infty 2^{1-k_c(t)}dt<\infty$ because $Y_t\ge t$. Tonelli now gives
$$
\int_0^\infty \mathbb E\kappa(k_c(Y_t))dt<\infty
\quad\Longleftrightarrow\quad I<\infty
\tag{6}
$$
for every $c>0$. The endpoint atom $u=1/2$, if present, contributes a finite term. By (5), for each fixed $n$ the rank is eventually sandwiched between $k_{c_1/2}(Y_t)$ and $k_{2c_2+1}(Y_t)$; the factor $n$ in (5) is absorbed since $Y_t\ge t$ and $n$ is fixed. Consequently $\int_0^\infty \kappa(L_t(n))dt$ converges or diverges a.s. according to (6), simultaneously for all initial ranks, by countability.

## 4. Clock, conclusions, and an explicit counterexample

Until the first birth from type $n$, its only carrier is the original individual, currently at level $k$. A parent event for it marks $k$ but none of the levels below $k$, giving rate $\kappa(k)$. Such an event does not move this individual, so its mark set is disjoint from the events that change its rank. At each fixed rank, the two clocks are independent Poisson thinnings. On entering the next rank, independent future increments restart the clocks. The rank path itself is autonomous whether or not a parent event has occurred. Thus the joint law of the rank path and first parent time is obtained by using an independent rate-one exponential clock on the integrated hazard, as in Labbé Lemma 4.6; equivalently, conditioning on the whole rank path gives no-birth probability $\exp[-\int_0^\infty \kappa(L_t(n))dt]$. This argument follows first up to finite time and bounded rank, then by nonexplosion and monotone limits. It does not condition a parent thinning on a rank-changing event from the same mark set. A first birth creates positive frequency at its event time, since its Bernoulli marks occupy fraction $u>0$ almost surely. With no birth the type remains a singleton at every time and has zero frequency.

In the divergent case the no-birth probability is zero at each $n\ge2$. In the finite case it is strictly positive there. Rank $1$ has a positive constant parent rate and reproduces almost surely in either case. Order preservation gives $L_t(n)\ge\max\{n,L_t(2)\}$, so in the finite case the hazards are dominated by the integrable $\kappa(L_t(2))$ and tend pointwise to zero as $n$ grows. Thus the no-birth probabilities tend to one. If only finitely many types had no birth, the indicators of ever giving birth would be eventually one, but Fatou's lemma bounds the probability of that event by the liminf of their probabilities, namely zero.

If $\int_{(1/2,1)}g(u)\nu(du)<\infty$, (1) has exactly the same convergence or divergence as Labbé's original $\int u\log(1/u)\nu(du)$. Without that near-$1$ assumption, take
$$
\nu(du)=\mathbf 1_{\{0<u<e^{-2}\}}\frac{du}{u^2\log^2(1/u)}+\sum_{j\ge1}j^{-2}\delta_{\,1-\exp(-e^j)}(du),
\qquad \Lambda(du)=u^2\nu(du).
$$
These are a finite $\Lambda$ with no endpoint atoms, infinite $\nu$ with $\int u\,d\nu<\infty$, and $\int u\log(1/u)\,d\nu=\infty$ by substituting $b=\log(1/u)$ on the density. For $b\ge e$, the large-jump integral in the denominator of $W(b)$ is at least $b\sum_{j\ge\lceil\log b\rceil}j^{-2}\gtrsim b/(1+\log b)$, hence $W(b)\lesssim 1+\log b$. The integral in (1) is bounded by a constant plus $C\int_e^\infty (1+\log b)b^{-2}\,db<\infty$. This is a counterexample within the stated hypotheses, not merely on the edge of the dust regime.
