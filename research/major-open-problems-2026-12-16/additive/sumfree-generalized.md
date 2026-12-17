# A prime filter for the Jing–Wu sum-free subset conjectures

For a fixed finite union $I$ of half-open arcs in $\mathbb T=\mathbb R/\mathbb Z$ with rational endpoints and $0\notin\overline I$, put $\alpha=\mu(I)>0$, with $\mu$ normalized Lebesgue measure.

**Theorem.** For every $N$-element set $A$ of positive integers, $N\ge2$,
$$
 \mathop{\rm ess\,sup}_{t\in\mathbb T}
 \#\{a\in A:at\in I\}
 \ \ge\ \alpha N+c_I\sqrt{\log N},\qquad c_I>0.
$$

In particular for **every** fixed pair $k>\ell>0$ of integers,
$$
 \mathscr M_{(k,\ell)}(N)
 \ \ge\ \frac{N}{k+\ell}
 +c_{k,\ell}\sqrt{\log N}.
$$
Here $\mathscr M$ is the least, over such $A$, of the maximum cardinality of $B\subseteq A$ satisfying $kB\cap\ell B=\varnothing$, with repetitions allowed. Indeed use
$$
 I=[\ell/(k^2-\ell^2), k/(k^2-\ell^2)).
$$
Its two sum-arcs $kI,\ell I$ have antipodal centers, lengths adding to one and matching half-open conventions, so they are disjoint. The arc is both of maximum possible measure (by Kneser's sumset inequality on the circle, applied to compact subsets) and inclusion-maximal: adding its right endpoint gives an equality using $k$ copies of the left endpoint and $\ell$ of the right, and any $x$ outside its closure lies in the complementary open arc $\ell I^\circ-(k-1)I^\circ$. Thus the theorem gives the analytic [Jing–Wu, arXiv:2011.09963, Conjecture 3](https://arxiv.org/pdf/2011.09963#page=3) with **one fixed maximal arc**, under the usual lower-bound interpretation of their notation $=\omega(N)$ (uniform divergence, not identical numerical maxima for all sets). They order the two indices oppositely. Together with [Jing–Wu, arXiv:2001.05632, Theorem 1.1(iv)](https://arxiv.org/pdf/2001.05632#page=3), this proves the proposed asymptotic in their Conjecture 2 and hence also their Conjecture 3.

More generally, for fixed integer coefficients $c_i$ with $\sum_i c_i\ne0$ and $Q=\sum_i|c_i|>1$, avoiding $\sum_i c_i x_i=0$ gives the same lower bound with main term $N/Q$. If all nonzero coefficients have the same sign, take the whole input set. Otherwise use the interior of the arc of center $1/(2|\sum_i c_i|)$ and length $1/Q$. It avoids zero in its closure, and the weighted sum is in the open unit-length interval centered at $1/2$ modulo one.

The argument extends [Han–Zhong, arXiv:2611.38923](https://arxiv.org/pdf/2611.38923), who proved the $\sqrt{\log N}$ gain for $(2,1)$, improving [Bedert’s 2025 unbounded improvement](https://arxiv.org/abs/2502.08624). The cited Jing–Wu papers and Bourgain give stronger gains for some other specific pairs, including $k=3\ell$, $k=5\ell$, and $k=2\ell$ with $\ell\ge2$. The new claim is the uniform scope over pairs, not a better rate in those cases. Their short-distance lemma is an input and the discontinuity and convexity arguments adapt theirs. A two-term positive filter at a prime congruent to $-1$ removes the obstruction to using their one-prime averaging for general rational arcs.

## 1. The filter

Take $f=1_I-\alpha$, let $M$ be a common denominator of the endpoints, and choose a fixed prime $p\equiv-1\bmod M$ by Dirichlet's theorem. For positive integers $q$ write $E_q h(t)=q^{-1}\sum_{j=0}^{q-1}h(t+j/q)$. Then
$$
 E_p f(t)=-f(-pt)/p \quad\text{a.e.}
$$
Indeed, for $[a,b)$ the centered count in the $p$ translates is $\{pa-pt\}-\{pb-pt\}=\{-pt-a\}-\{-pt-b\}$ away from endpoints, the negative of its centered indicator at $-pt$. Sum over disjoint arcs. Consequently
$$
 g(t)=f(t)+p^{-1}f(-pt)
 \quad\text{satisfies}\quad
 E_p g=0,\qquad g(t)=-c,\quad c=(1+1/p)\alpha>0
$$
where the first equality is a.e. and the second in a neighborhood of zero. It has mean zero, rational breakpoints of denominator dividing $M'=pM$, and jumps in $p^{-1}\mathbb Z$. Use right-continuous representatives when needed, ignoring finite sets.

For finite $B$ put $G_B(t)=\sum_{b\in B}g(bt)$. If $T$ is the essential supremum of $\sum_{a\in A} f(at)$, then
$$
 G_A(t)\le U=(1+1/p)T\quad\text{a.e.}
$$
It suffices to bound $U$ below.

## 2. A nonconcentration bound

For every nonempty $B$,
$$
 \mu\{|G_B|\ge 1/(2p)\}\ge \rho_I>0. \tag{1}
$$
In fact $G_B$ is constant negative near zero and has mean zero, so it has at least one jump, each jump is a nonzero multiple of $1/p$, and all jump locations are rational and different from zero. At a reduced fraction $u/d$ the jump is a sum of contributions determined by tests
$$
 bu/d\equiv v/M'\pmod 1.
$$
For each $b$ with $d\nmid M'b$ no test succeeds, and otherwise whether it succeeds depends only on $u\bmod\gcd(d,M')$: the order of $b/d$ in $\mathbb T$ divides both $d$ and $M'$. Consequently, for each reduced denominator $d$ at which there is a jump, at least $\varphi(d)/M'$ of the reduced numerators give jumps. This uses equal fibers of $(\mathbb Z/d)^\times\to(\mathbb Z/\gcd(d,M'))^\times$.

Let $\mathcal D$ be these denominators and $J=\sum_{d\in\mathcal D}\varphi(d)$. [Han–Zhong, Lemma 3.3](https://arxiv.org/pdf/2611.38923#page=6), based on estimates of Koukoulopoulos–Maynard–Yang, bounds the number of ordered distinct pairs of reduced fractions with denominators in $\mathcal D$ and circular distance at most $\delta/J$ by $C\sqrt\delta J$ for $0<\delta<1/4$. Choose $\delta$ so that $C\sqrt\delta<1/(2M')$. At least $J/(2M')$ jumps are isolated to this scale. On at least one side of each, $|G_B|\ge1/(2p)$ throughout the adjacent open interval of length $\delta/(2J)$. These intervals are disjoint, proving (1).

## 3. The valuation chain

Start with $B_0=A$. While $B_{i-1}$ is nonempty take $s=\min_{b\in B_{i-1}}v_p(b)$, $q_i=p^{s+1}$, $B_i=\{b\in B_{i-1}:q_i\mid b\}$ and $C_i=B_{i-1}\setminus B_i$. Write $L$ for the number of steps until $B_L=\varnothing$. Since $g$ has zero $p$-average,
$$
 E_{q_i}G_{B_{i-1}}=G_{B_i}.
$$
Indeed, the summands from $B_i$ are unchanged and each summand from $C_i$ averages over $p$ equally spaced translates. Thus $Y_i=U-G_{B_i}\ge0$ a.e., of mean $U$, and $Y_i=E_{q_i}Y_{i-1}$. Since $Y_{i-1}$ is invariant under translation by $p/q_i$,
$$
 Y_{i-1}(t)\le\sum_{j=0}^{p-1}Y_{i-1}(t+j/q_i)=pY_i(t)
$$
a.e. Each $Y_i$ has constant value $U+c|B_i|$ near zero. Iteration there gives
$$
 U+cN\le p^L U. \tag{2}
$$

Set $K=8U/\rho_I$. Since $Y_i-Y_{i-1}=G_{C_i}$, by (1) and Markov's inequality, the event
$$
 |Y_i-Y_{i-1}|\ge1/(2p),\qquad Y_i,Y_{i-1}\le K
$$
has measure at least $\rho_I/2$. For $\Phi(u)=(K-u)_+^2$, convexity gives
$$
 \Phi(Y_{i-1})-\Phi(Y_i)-\Phi'(Y_i)(Y_{i-1}-Y_i)\ge0,
$$
with the left side equal to $(Y_{i-1}-Y_i)^2$ when both arguments are at most $K$. The linear term integrates to zero because $Y_i=E_{q_i}Y_{i-1}$ and $Y_i$ is invariant under translation by $1/q_i$. Thus the drop in the integral of $\Phi$ per step is at least $\rho_I/(8p^2)$. Summing gives $K^2\ge L\rho_I/(8p^2)$. Combined with (2) this gives $U\gg_I\sqrt{\log N}$: if $U<\sqrt N$ then $L\gg_I \log N$ for large $N$, and $L\ge1$ covers bounded $N$. $\square$

The distinct-entries upper bound is handled separately by a [dilation companion](sumfree-restricted.md). An [exact-arithmetic replay of the finite filter identity](sumfree-filter-check.js) is included; the proof does not depend on it.
