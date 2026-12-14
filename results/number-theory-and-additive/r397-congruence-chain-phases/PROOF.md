# The joint fluctuations of Erdős's prime and divisor congruence chains

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

We determine the distributions at additive scale for two statistics of [Erdős, *Some unconventional problems in number theory*, Astérisque 61 (1979), p. 81](https://www.numdam.org/item/AST_1979__61__73_0.pdf#page=10). As in [Problem 696](https://www.erdosproblems.com/696), let $h(n)$ be the greatest number of terms of a strictly increasing sequence of prime divisors of $n$ in which each term after the first is congruent to $1$ modulo the preceding one. Define $H(n)$ in the same way using arbitrary positive divisors, including $1$. The values at $n=1$ play no role.

The leading orders are **prior work**. See the [problem history and credits](https://erdosproblems.ai/wiki/problems/divisors/E0696), including Treasure42's order estimates and David Turturean's [*Normal orders of the Erdős chain functions* (April 2026)](https://github.com/davidturturean/erdos-696/blob/main/paper/erdos_696_paper.tex). Turturean gives $h(n)\sim\frac12\log_* n$ and $H(n)\sim\log_* n$ in natural density. His [concluding remarks](https://github.com/davidturturean/erdos-696/blob/main/paper/erdos_696_paper.tex#L1996-L2035) discuss the additive error, moment control, and a possible limiting distribution after centering and normalizing. Our answer to the distribution question is a pair of random shifts observed through a moving lattice: the family has phase limits, but **no deterministic affine normalization of either statistic gives a single nondegenerate limit**. We make use of the bad-pair and prime-residue ideas in the earlier work. The fixed-modulus divisor-successor threshold $1/\log2$ is due to [R. R. Hall (1992)](https://doi.org/10.1016/0022-314X(92)90096-8), answering Erdős's related [Problem 697](https://www.erdosproblems.com/697); §2 gives the summable control needed here for random moduli.

## 1. Joint phase theorem

All logs are natural. Fix the continuous increasing function $A$ on $[1,\infty)$ given by
$$
A(t)=\frac{t-1}{e-1}\quad(1\le t\le e),\qquad
A(t)=1+A(\log t)\quad(t\ge e).
$$
Thus $A(t)=\log_* t+O(1)$ with any of the usual conventions; with $\log_* t$ the number of logs needed to reach $[1,e]$ from $t\ge1$, it is $\max(0,\lceil A(t)-1\rceil)$. Write $\log^{(j)}$ and $\exp^{(j)}$ for iterates.

Use one random collection $\mathcal D$ of divisors: independently for each prime $p$ choose $V_p$ with $\Pr(V_p\ge r)=p^{-r}$ for integers $r\ge0$, and put
$$
\mathcal D=\{d\ge1:v_p(d)\le V_p\text{ for every }p\}.
$$
For $k\ge1$ let $P_k,D_k$ be the least possible last term of a chain of length $k$ in the primes of $\mathcal D$, respectively in all of $\mathcal D$. Define
$$
U=\lim_{k\to\infty}(A(P_k)-2k),\qquad
V=\lim_{k\to\infty}(A(D_k)-k).
\tag{1}
$$

**Theorem.** Almost surely these endpoints exist and the limits in (1) are finite. Both marginal laws are atomless and unbounded above. For $n$ uniform on $1,\ldots,x$ as the integer $x\to\infty$, the following approximation holds in total variation:
$$
\boxed{\displaystyle
d_{\rm TV}\left(\mathcal L(h(n),H(n)),\
 \mathcal L\!\left(
 \left\lfloor\frac{A(x)-U}{2}\right\rfloor,\
 \lfloor A(x)-V\rfloor\right)\right)\longrightarrow0 .
}
\tag{2}
$$
No independence of $U,V$ is asserted. For each $p>0$,
$$
\sup_{x\ge2}\mathbb E_x\left[
 |h(n)-A(x)/2|^p+|H(n)-A(x)|^p\right]<\infty .
\tag{3}
$$

In particular along $A(x)=2m+\theta+o(1)$ with integers $m\to\infty$ and fixed $\theta$,
$$
(h(n)-m,H(n)-2m)
\ \Rightarrow\
\left(\left\lfloor\frac{\theta-U}{2}\right\rfloor,
 \lfloor\theta-V\rfloor\right),
\tag{4}
$$
also in total variation, with convergence of all polynomial moments. All phases occur since $A$ increases to infinity with increments $A(x+1)-A(x)\to0$. As shown in §6 there is no global nondegenerate distributional limit after any deterministic centering and positive scaling depending on the sampling bound $x$. We also get $h(n)=\frac12\log_* n+O(g(n))$ and $H(n)=\log_* n+O(g(n))$ in natural density for **every** $g(n)\to\infty$.

## 2. Successor bounds for all present moduli

For an integer $b\ge2$, write $S_D(b)$ for the least $d>1$ in $\mathcal D$ with $d\equiv1\bmod b$, and $S_P(b)$ for the least such prime. They exist almost surely, simultaneously for all $b$, since the prime reciprocal series in this class diverges for each fixed $b$ and the prime selections are independent. Every candidate is coprime to $b$. Thus each of these two variables is independent of $\{b\in\mathcal D\}$.

Put $\gamma=1/\log 2$. We shall use that for any fixed $0<\epsilon<1/10$ and some $c_\epsilon>0$,
$$
\begin{aligned}
\Pr\!\left(\log\log S_P(b)\notin[b^{1-\epsilon},b^{1+\epsilon}]\right)&\ll_\epsilon b^{-c_\epsilon},\\
\Pr\!\left(\log S_D(b)\notin[b^{\gamma-\epsilon},b^{\gamma+\epsilon}]\right)&\ll_\epsilon b^{-c_\epsilon}.
\end{aligned} \tag{5}
$$
Multiplying by $1/b$ and summing now shows that with probability $1-O_\epsilon(B^{-c_\epsilon})$ these estimates on successor size hold for **every** $b\in\mathcal D$ above $B$. By countably many choices of $\epsilon$ tending to zero, the exponents are $1+o(1),\gamma+o(1)$ almost surely along the present moduli.

### Prime mass and residues

We use the classical Siegel–Walfisz theorem (Davenport, *Multiplicative Number Theory*, Ch. 22) in prime-counting form. For fixed $\sigma>0$ and $Z\ge Y=\exp(b^\sigma)$, uniformly for $(a,b)=1$,
$$
\sum_{\substack{Y<p\le Z\\ p\equiv a\bmod b}}\frac1p
=\frac{\log\log Z-\log\log Y}{\varphi(b)}+O_{\sigma,M}(b^{-M})
\tag{6}
$$
for any fixed $M$. Indeed $b\le(\log t)^{1/\sigma}$ on the range. The prime-counting error $O_\sigma(t\exp(-c_\sigma\sqrt{\log t}))$ contributes after partial summation at most $O_\sigma((1+\sqrt{\log Y})\exp(-c'_\sigma\sqrt{\log Y}))$.

For primes take $\sigma=1/2$. Up to $Y$ the reciprocal sum of all integers $>1$ congruent to 1 modulo $b$ is $O(b^{-1/2})$. From $Y$ to $\exp^{(2)}(b^{1-\epsilon})$ the prime reciprocal sum is $O_\epsilon(b^{-\epsilon/2})$ by (6) and $\varphi(b)\gg_\epsilon b^{1-\epsilon/2}$, the latter following from the Euler product by absorbing finitely many small primes. This proves the lower bound on $S_P$ outside the claimed error. Up to $\exp^{(2)}(b^{1+\epsilon})$ the mass above $Y$ is at least $b^\epsilon/2$ for large $b$, so the probability of no selection there in the class is at most $\exp(-b^\epsilon/2)$.

For the divisor bounds we use $\sigma=\epsilon/8$ and $Z$ such that $\log\log Z-\log\log Y\asymp_\epsilon\log b$. The exponents for $Y<p\le Z$ may be replaced by independent $\mathrm{Pois}(1/p)$ variables with total variation error $O(\sum_{p>Y}p^{-2})=O(1/Y)$, by comparing the masses at 0, 1, and the remaining tail. Equivalently take a Poisson number $K$ of labels of mean $\sum_{Y<p\le Z}1/p$, then choose the prime names independently with probabilities proportional to $1/p$. By (6) their residues can be coupled to independent uniform elements of $(\mathbb Z/b\mathbb Z)^\times$ with probability of any mismatch $O_{\epsilon,M}(b^{-M})$. Indeed sum (6) in absolute error over the at most $b$ classes, using a larger exponent $M$ there, normalize by the total mass and multiply by $\mathbb E K$. These replacements are independent of the smaller primes. Each label may be used once; selecting several labels of the same prime is permitted up to its exponent. No conditioning on the individual sizes of the prime names will be needed.

### Lower bound on $S_D$

Set $Z=\exp(b^{\gamma-\epsilon})$ and let $R=\prod_{p\le Y}p^{V_p}$. The probability of any selected divisor $d\equiv1\bmod b$ with $1<d\le\exp(b^{2\sigma})$ is at most $O(b^{2\sigma-1})$, by summing $1/d$ in the progression. Also $\mathbb E\log R=\sum_{p\le Y}\log p/(p-1)\ll\log Y$ by Mertens, so $\Pr(R>\exp(b^{2\sigma}))\ll b^{-\sigma}$. Every other successful candidate through $Z$ uses at least one high label.

Write $\Omega(R)=\sum_{p\le Y} V_p$. In the Poisson model for the high labels, for fixed $1<z<2$,
$$
\mathbb E z^{\Omega(R)+K}
=\prod_{p\le Y}\frac{1-1/p}{1-z/p}\,
 \exp\!\left((z-1)\sum_{Y<p\le Z}\frac1p\right)
\ll_z b^{(\gamma-\epsilon)(z-1)}.
$$
Choosing $z$ sufficiently close to 1 and using Markov gives $\Omega(R)+K\le(\gamma-\epsilon/2)\log b$ outside probability $O_\epsilon(b^{-c_\epsilon})$. Given $R,K$ in this range there are at most $2^{\Omega(R)+K}\le b^{1-(\epsilon/2)\log 2}$ choices of low divisor and nonempty high subset. Each has chance at most $1/\varphi(b)$ of product 1 modulo $b$, using the uniform residues and dropping the total-size constraint. The union bound and $\varphi(b)\gg_\epsilon b^{1-(\epsilon/4)\log2}$ prove the required estimate.

### Upper bound on $S_D$

Set $Z=\exp(b^{\gamma+\epsilon/2})$. By Mertens the Poisson mean is $(\gamma+3\epsilon/8)\log b+O(1)$; hence with failure probability $O_\epsilon(b^{-c_\epsilon})$ there are at least
$m=\lfloor(\gamma+\epsilon/4)\log b\rfloor$
labels by the Poisson lower-tail bound. Use the first $m$ in their independent sampling order. Every subset product is at most
$Z^m\le\exp(b^{\gamma+\epsilon})$
for large $b$. The products of distinct nonempty subsets of independent uniform elements of the group of units are pairwise independent and uniform: each has an independent uniform factor, and for two different subsets a label in just one makes that product uniform even conditional on all other labels, hence independent of the second product. Thus the number of nonempty products equal to 1 in the group has mean $(2^m-1)/\varphi(b)$ and variance at most that mean. The probability of no such product is at most the reciprocal mean, $O_\epsilon(b^{-c_\epsilon})$. This completes (5).

### Crude lower bounds for ordinary integers

For $n$ uniform up to $x$, with probability $1-O(B^{-c})$ uniformly in $x$, **all** prime-chain edges $b\to d$ with $b\ge B$ satisfy $d\ge\exp^{(2)}(\sqrt b)$, and all divisor-chain edges with $b\ge B$ satisfy $d\ge\exp(\sqrt b)$. Indeed $\Pr(b,d\mid n)\le1/(bd)$ since $\gcd(b,d)=1$. The reciprocal sum of the too-small prime successors is $O(b^{-c})$ by the prime calculation above, and of the too-small divisor successors is $O(b^{-1/2})$ by summing the progression. Sum over $b\ge B$. The identical bound holds for $\mathcal D$.

## 3. Tower coordinates and the limiting shifts

For either endpoint sequence write $z_k=P_k$ or $D_k$, and respectively use $(j,\lambda)=(2,1)$ or $(1,\gamma)$. The endpoints exist almost surely by §2, and increase strictly: the penultimate term of any length $k+1$ chain is at least $z_k$. Appending the least successor of $z_k$ bounds $z_{k+1}$ above. For the lower bound apply the simultaneous estimates to the penultimate term of a minimizing chain. Since powers with positive exponent are increasing, this proves
$$
\log^{(j)} z_{k+1}= z_k^{\lambda+o(1)}
\quad\text{almost surely.} \tag{7}
$$
This does not require that successive minimizing chains have common prefixes.

Here are details of the deterministic comparison. The piecewise smooth $A$ has derivative bounded above by 1 and below by $c/t^2$ for some $c>0$ away from the joins, by induction from $A'(t)=A'(\log t)/t$ and $t\ge(\log t)^2$ for $t\ge e$. Hence for large $t$,
$$
\frac{c}{t(\log t)^2}\le A'(t)\le \frac1{t\log t}
$$
away from the joins, with the corresponding integral bounds across joins. Uniformly for $a$ in a compact subinterval of $(0,\infty)$,
$$
|A(t^a)-A(t)|=|A(a\log t)-A(\log t)|\ll 1/\log\log t. \tag{8}
$$
If $z_{k+1}\ge\exp^{(j)}(\sqrt{z_k})$, then $\log\log z_{k+1}\ge\frac12\log z_k$, at least twice $\log\log z_k$ for large $z_k$. Thus (7)–(8) show that $R_k=A(z_k)-jk$ converges, with
$$
|R_\infty-R_{k+1}|\ll 1/\log\log z_{k+1}\ll1/\log z_k
\tag{9}
$$
eventually. In particular these limits give the two finite variables (1). The same geometric summation gives the one-sided bound on any chain $b_1,\dots,b_s$ with $b_1$ sufficiently large and $b_{i+1}\ge\exp^{(j)}(\sqrt{b_i})$:
$$
A(b_s)\ge A(b_1)+j(s-1)-O(1/\log\log b_1). \tag{10}
$$

For unboundedness above require that no prime below a large $B$ is selected. This event has positive probability. The probability of any violation of the crude edge bounds at $b\ge B$ conditional on this event is still $O(B^{-c})$, since conditioning away small primes only deletes divisors in the independent model. Then all prime chains, and all divisor chains after at most the term 1, start at or above $B$. Formula (10) forces $U\ge A(B)-2-O(1)$ and $V\ge A(B)-2-O(1)$ on this positive-probability event, proving the assertion.

## 4. No atoms

From (7) and (9),
$$
A^{-1}(jk+R_\infty)=z_k^{\lambda+o(1)} \qquad\text{almost surely}. \tag{11}
$$
Indeed $jk+R_{k+1}=A(\log^{(j)}z_{k+1})=A(z_k^{\lambda+o(1)})$. For fixed small $\eta>0$ the gaps in $A$ between this point and $z_k^{\lambda\pm\eta}$ are at least a constant times $\eta/(\log\log z_k)^2$ by applying the lower derivative bound at scale $\log z_k$ after one log. They dominate (9), which gives (11).

We use the following elementary fact on $\mathcal D$:
$$
\lim_{\delta\downarrow0}\limsup_{T\to\infty}
\Pr\big(\exists d\in\mathcal D:\ |\log d-T|\le\delta T\big)=0.
\tag{12}
$$
Here is a proof. Put $Y=\exp(\delta T)$, $Z=\exp(\delta^{1/10}T)$. The total log contributed by primes up to $Y$ is at most $\delta^{9/10}T$ except on a set of probability $O(\delta^{1/10})$ by the expectation estimate of §2. Similarly all primes up to $Z$ contribute less than $(1-\delta)T$ except on a set of the same order. Hence a witness must have a prime above $Z$, and its part from $(Y,\exp(2T)]$ has log in $[T-2\delta^{9/10}T,T+\delta T]$ for small $\delta$.

Replace the exponents in this last band by independent Poisson labels as in §2, at cost $o_{T\to\infty}(1)$ for fixed $\delta$. Their count has mean $\log(2/\delta)+o(1)$, so after $T\to\infty$ the probability that it exceeds $1.1\log(1/\delta)$ tends to zero as $\delta\downarrow0$. Given the remaining count range, take a subset of labels and a designated pivot label in that subset. Fixing the names of the others forces the pivot log into an interval of length at most $3\delta^{9/10}T$ above $\delta^{1/10}T$. By Mertens the total reciprocal mass there is at most $O(\delta^{4/5})+o_{T\to\infty}(1)$, hence this also bounds the conditional probability since the total band mass is at least one. There are at most
$O(\log(1/\delta)\,\delta^{-1.1\log 2})$
choices of subset and pivot. As $1.1\log2<4/5$, the union bound proves (12).

For any proposed atom $r$ of $R_\infty$, set
$T_k=\lambda^{-1}\log A^{-1}(jk+r)$
for all large $k$. This is a deterministic sequence tending to infinity. On the event $R_\infty=r$, (11) gives $\log z_k/T_k\to1$. For every fixed small $\delta$ this event is contained up to a null set in the eventual occurrence of the events in (12) at $T_k$. Their lower limiting probability therefore bounds the atom from above. Letting $\delta\downarrow0$ proves absence of atoms for each marginal.

## 5. Arithmetic transfer at a moving terminal height

Let $L=\log\log x,\ y=x^{1/L^2}$. For large $x$ the joint law of the entire valuation vector through $y$ under the uniform integers differs from the independent law by
$$
O(\exp(-L^2/5))
\tag{13}
$$
in total variation. To see this, a bounded test $f$, $|f|\le1$, of these valuations is a function of the $y$-smooth part $a$ of the input. Write
$f(a)=\sum_{d\mid a}c_d$ by Möbius inversion, with $|c_d|\le2^{\omega(d)}$. The divisibility probabilities of each $y$-smooth $d$ differ from $1/d$ by at most $1/x$ and are no larger than $1/d$. Through $d\le x^{1/3}$ the resulting error is at most $O(x^{-2/3}\log x)$ by $2^{\omega(d)}\le\tau(d)$. For the remaining terms put $s=1/\log y$. The absolute sum in either model is bounded by
$$
x^{-s/3}\prod_{p\le y}\left(1+\frac{2}{p^{1-s}-1}\right)
\ll \exp(-L^2/3)(\log y)^2 .
$$
Indeed $\sum_{p\le y}(p^s-1)/p\ll s\sum_{p\le y}(\log p)/p\ll1$, and the terms of order $p^{-2+2s}$ sum to $O(1)$. This proves (13), including all prime powers.

Couple these two vectors using (13), retaining the full independent model beyond the cutoff by its conditional law. We have
$$
A(y)=2+A(L-2\log L)=A(x)+o(1).
$$
For either statistic write $F=h$ or $H$, with $z_k,j,R_\infty$ as in §3. We claim on this coupling that
$$
\Pr\left(F(n)=\left\lfloor\frac{A(x)-R_\infty}{j}\right\rfloor\right)\to1 .
\tag{14}
$$
The distance of $A(x)-R_\infty$ to $j\mathbb Z$ is at most $\eta$ with probability tending to zero as $\eta\downarrow0$, uniformly in $x$: the pushforward of the atomless marginal to the circle of circumference $j$ is atomless, and use compactness. Work away from this exceptional event for fixed small $\eta$ and write $k=\lfloor(A(x)-R_\infty)/j\rfloor$. We have $k\to\infty$ in probability and $|R_k-R_\infty|<\eta/3$ with probability tending to one, interpreting this event only for $k\ge1$. This follows from a.s. convergence on the fixed independent law, or by taking a supremum on its tail. Thus
$$
A(z_k)=jk+R_k\le A(x)-2\eta/3<A(y)
$$
for large $x$ on the indicated good event. The entire model chain ending at $z_k$ transfers to the integer through the matched valuations.

For the converse use the arithmetic crude edge estimates of §2 with any deterministic $B\to\infty$ satisfying $B=o(A(x))$. With probability tending to one we have $k\ge B$. If there is a chain of length $k+1$, its penultimate term $b$ is at least $k$, and the last edge implies
$$
A(x)\ge A(b)+j-O(1/\log\log B)
$$
by (8). Hence $b<y$ for large $x$. The prefix of length $k$ transfers to the independent model, so $b\ge z_k$. We would obtain
$A(x)\ge j(k+1)+R_\infty-\eta/3-o(1)$,
contrary to our distance from $j\mathbb Z$. This proves (14) by letting $\eta\downarrow0$. The argument uses the same coupling for the two statistics, proving (2). This upper bound is why no independence approximation at primes comparable to $x$ is needed.

## 6. Moments and phase dependence

We prove the stronger tail estimate, for each fixed $q>0$,
$$
\sup_{x\ge2}\Pr_x\big(|F(n)-A(x)/j|>t\big)\ll_q (1+t)^{-q}. \tag{15}
$$
For the upper tail fix an integer $m>q+2$ and take $B=\exp(t^{2^{-m}})$ for large $t$. Off the event of probability $O(B^{-c})$ from §2, (10) bounds the number of chain terms at or above $B$ by $A(x)/j+O(1)$. Let $C_B(n)$ count divisors below $B$. Its $m$th moment is at most the corresponding independent model moment, by expansion over $m$-tuples and the upper bound for divisibility by their least common multiple. In the model this count is at most $\prod_{p\le B}(V_p+1)$, so
$$
\mathbb E_x C_B(n)^m
\le\prod_{p\le B}\left(1+\frac{2^m-1}{p}+O_m(p^{-2})\right)
\ll_m(\log B)^{2^m-1}\ll_m t.
$$
Markov at $t-O(1)$ gives the desired bound.

For the lower tail we may assume $A(x)>jt$, else the event is empty. Take $B=e^t$. The model has a selected prime between $B$ and $B^B$ except with probability $O(1/B)$ by Mertens. Begin with any such prime and append least model successors of the required type. By (5) and its summation, off probability $O(B^{-c})$ this gives a chain $b_1,b_2,\ldots$ with
$$
\exp^{(j)}(\sqrt{b_i})\le b_{i+1}\le \exp^{(j)}(b_i^2)
$$
at every stage. By (8) and geometric summation in the other direction,
$$
A(b_s)\le A(B^B)+j(s-1)+O(1),\qquad A(B^B)=2+A(t+\log t)=O(1+\log t).
$$
On the matched-valuation event of (13), using all terms through $y$ yields $F(n)\ge(A(y)-A(B^B))/j-O(1)\ge A(x)/j-O(1+\log t)$ for large $t$. The failure probability in (13) is smaller than any fixed power of $1/t$ here, since $A(x)=2+A(L)\le2+L$ for large $x$. This completes (15).

Taking $q>p$ proves (3), and taking larger moments proves uniform integrability for every polynomial in (4). The distributional assertion (4) follows from (2) and atomlessness at the two floor boundaries. The natural-density assertion of §1 follows by tightness and the bounded change from $A(x)$ to $\log_* n$ for $n\in[\sqrt x,x]$.

Finally, consider one statistic $F$. At phases $A(x)=jm+\theta+o(1)$, $F(n)-m$ converges in total variation to
$$
Y_\theta=\left\lfloor(\theta-R_\infty)/j\right\rfloor .
$$
Each law is nondegenerate by unboundedness above of $R_\infty$. These laws vary continuously in total variation for $0\le\theta\le j$ by atomlessness, and the two endpoint laws differ by a shift of one. Hence they include uncountably many distinct laws.

If $(F(n)-a_x)/s_x$, with deterministic $a_x$ and $s_x>0$, had a nondegenerate weak limit, each of those phase laws would have to be an affine copy of the same limit. Indeed, on each phase subsequence the scales cannot escape to infinity on a further subsequence by tightness of $F-m$ and nondegeneracy of the proposed limit. They cannot tend to zero on a further subsequence either: two distinct atoms of the phase law retain positive masses and would separate without bound. With scales bounded above and below, tightness bounds $a_x-m$ as well, and extracting convergent parameters proves the affine-copy assertion. But there are only countably many integer-supported affine copies of a fixed nondegenerate discrete law: the images of two distinct atoms must be integers and determine the map. This contradiction finishes the proof.
