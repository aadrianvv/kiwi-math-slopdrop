# Finite near-one critical LIS has a centered one-stable fluctuation

This companion concerns the joint finite-size near-one regime. It is separate from the [law of large numbers](NEAR-ONE-FINITE.md) and the [successive-limit stationary fluctuation](NEAR-ONE-STABLE.md).

Let $`q=q_n`$, $`c_n=q\log n\to c\in(0,\infty)`$, and $`L_{n,1-q}`$ denote the recursive separable LIS length. Write
```math
 g_m(q)=\frac{\mathbb E L_{m,1-q}}m,\qquad
 \kappa=\frac{\log(3/2)}4 .
```
Let $`\gamma`$ be Euler's constant and $`\mathcal S`$ the one-stable random variable in the cutoff-one compensation convention
```math
 \log\mathbb E e^{it\mathcal S}
    =\frac12\int_0^\infty
       (e^{itx}-1-itx\mathbf1_{x\le1})\,\frac{dx}{x^2}.
```
Then
```math
 \frac{L_{n,1-q}/(n g_n(q))-1}{q}
       -\frac12\log\frac1{2q}\ \Longrightarrow\ -\mathcal S.
 \tag{1}
```
The mean and the fully explicit center are
```math
 \begin{split}
 g_n(q)
 &=e^{-c_n/2}\left[1+q\left(\frac{1-\gamma-\log 2}{2}
                               -\kappa c_n\right)+o(q)\right],\\
 \frac{e^{c_n/2}L_{n,1-q}/n-1}{q}
     -\frac12\log\frac1q
 &\ \Longrightarrow\ -\mathcal S+\frac{1-\gamma}{2}-\log 2-\kappa c .
 \end{split}
 \tag{2}
```
The fluctuation theorem is not asserted at $`c=0`$, where finite-size effects may be on the $`q`$ scale or larger if $`q`$ decays too quickly. The [sparse bridge](SPARSE-STABLE.md) covers the portion with rising expected mark count; the exact finite LLN remains valid throughout. No mean or variance convergence is implied for the centered stable variable.

## 1. Local deterministic-size means

Use the elementary same-tree Yule comparison in the [finite-LLN proof](NEAR-ONE-FINITE.md). In that notation let $`m_q(t)=\mathbb E Z_q(t)`$ for the unnormalized score, $`Y_q(t)=Z_q(t)/m_q(t)`$, $`B_q(t)=e^{-t}m_q(t)`$, and $`h_q(t)=\mathbb E\min(Y_q(t),Y_q'(t))`$. Then
```math
 B_q'(t)=-q h_q(t) B_q(t),\quad 0<B_q(t)\le1,
 \qquad h_q(t)=\frac12+O_{C_0}(q\log(1/q))
 \tag{3}
```
uniformly $`2\log(1/q)\le t,\ qt\le C_0`$. The comparison also couples $`Y_q(t)`$ to the *actual* $`e^{-t}N(t)`$ with mean absolute error $`O_{C_0}(q\log(1/q))`$ there. These inputs require no fixed-bias stationary theorem.

Uniform restriction consistency in [Féray–Rivera-Lopez, Proposition 3.10](https://arxiv.org/abs/2306.04278) implies $`g_m(q)`$ is nonincreasing in $`m`$: restricting any chosen optimal increasing subsequence to a uniformly sampled $`k`$-subset retains $`k/m`$ times its expected length, and the induced permutation has law $`L_{k,1-q}`$. Also
```math
 B_q(t)=\mathbb E g_{K(t)}(q),
```
where $`K(t)`$ has the size-biased geometric law with masses $`e^{-2t}k(1-e^{-t})^{k-1}`$. We may realize $`K(t)`$ as a sum of two independent positive geometrics of parameter $`e^{-t}`$, minus one. Couple the geometrics at different $`t`$ by the same two unit exponentials via the inverse floors. This makes $`K(t)`$ nondecreasing in $`t`$.

There is an absolute $`C`$ such that for all $`m,k\ge1`$,
```math
 |g_k(q)-g_m(q)|\le Cq\,(1+|\log(k/m)|).
 \tag{4}
```
For all large $`m`$, under the above coupling $`K(\log m)\le m`$ and $`K(\log(8m))\ge2m`$ occur jointly with a fixed positive probability: normalized by $`m`$, these two counts tend almost surely to $`E_1+E_2`$ and $`8(E_1+E_2)`$ respectively, with $`E_i`$ independent unit exponentials. Restrict for instance to $`0.4<E_1+E_2<0.8`$. By monotonicity the expected difference of the two $`g`$'s bounds a fixed constant times $`g_m-g_{2m}`$; (3) gives a bound $`q\log 8`$ on that expected difference. The remaining finite set of $`m`$'s follows by requiring no negative sign in the size-$`2m`$ tree, which gives $`1-g_{2m}\le(2m-1)q`$. Iterate the dyadic estimate to obtain (4).

We now prove a first-order mean de-Poissonization formula. For $`c_n\to c\in(0,\infty)`$, put $`b=e^{-c/2}`$. Then
```math
 g_n(q)=B_q(\log n)+\frac{q b}{2}\psi(2)+o(q),
 \qquad \psi(2)=1-\gamma .
 \tag{5}
```
First (4) yields $`|g_n-B_q(\log n)|=O(q)`$, since $`\mathbb E|\log(K(\log n)/n)|`$ is uniformly bounded. For this log bound and its uniform integrability, $`K(\log n)`$ dominates one geometric of mean $`n`$, so $`\Pr(K/n<x)\le x`$ for $`x<1`$; also $`\mathbb EK\le2n`$, so $`\Pr(K/n>x)\le2/x`$ for $`x\ge1`$. In logarithmic coordinates both tails are therefore uniformly exponential.

Consider the nonincreasing functions $`f_n(x)=[g_{\max(1,\lfloor nx\rfloor)}(q)-B_q(\log n)]/q`$ on $`x>0`$, bounded by $`C(1+|\log x|)`$ using (4). From any subsequence take a Helly subsequence converging at continuity points of a nonincreasing $`f`$. Under the same inverse-floor coupling $`K(\log n+z)/n\to e^z G`$ almost surely for fixed $`z`$, with $`G=E_1+E_2`$ a unit-rate gamma of shape two. The logarithmic bounds, uniform integrability, and monotone squeeze at continuity points give convergence of the averages of $`f_n`$ against these moving inputs. On the other hand by (3) and the LLN mean estimate,
```math
 \frac{B_q(\log n+z)-B_q(\log n)}q\ \longrightarrow\ -bz/2
 \quad(z\in\mathbb R).
```
Thus $`\mathbb E f(e^zG)=-bz/2`$. These gamma integrals uniquely determine
$`f(x)=-\frac b2(\log x-\psi(2))`$: their difference for the two functions is the Laplace transform of their difference multiplied by $`x`$ at every positive rate. Uniqueness follows, for example, by taking integer rates and using polynomial density after the change of variable $`v=e^{-x}`$; the logarithmic bound is integrable after the change. Equality almost everywhere extends to every continuity point by monotonicity. This identifies every subsequential limit, and (5) is evaluation at one.

For each fixed $`A>0`$, (5) also holds uniformly with $`n`$ replaced by $`m\in[nq^A,n]`$ and the same limit $`b`$, by the subsequence criterion since $`q\log m\to c`$ uniformly there. Equation (3) integrated over that logarithmic interval gives
```math
 \frac{g_m(q)}{g_n(q)}
      =1+\frac q2 \log(n/m)+o(q)
 \quad\text{uniformly for }nq^A\le m\le n.
 \tag{6}
```
Indeed the local logarithmic interval has length at most $`A\log(1/q)`$, so the error from the $`O(q\log(1/q))`$ term in $`h_q`$, and the error from exponentiating, are both $`O_A(q^2\log^2(1/q))=o(q)`$. The common first-order de-Poisson correction in (5) cancels on taking the difference; $`B_q(\log n)/g_n=1+O(q)`$ suffices in the leading log term.

We will also use
```math
 \mathbb E|L_{m,1-q}/m-g_m(q)|=O\big(\sqrt{q\log(1/q)}+m^{-1}\big)
 \quad(nq^A\le m\le n).
 \tag{7}
```
At Yule time $`\log m`$ the same-tree comparison gives $`\mathbb E|Z_q(t)/m-B_q(t)N(t)/m|=O(q\log(1/q))`$, uniformly on this range. For a deviation $`\epsilon\in[4/m,1]`$ around $`B_q(t)`$ in the size-$`m`$ score, condition the geometric count to lie within one-sided distance $`\epsilon m/4`$ of $`m`$ on the appropriate side. That count event has probability $`\gtrsim\epsilon`$; embedded monotonicity implies the Yule difference exceeds $`\epsilon/2`$ in the chosen direction with at least the fixed-size deviation probability on each such count. Markov bounds the deviation probability by $`Cq\log(1/q)/\epsilon^2`$. Integrate its minimum with one and include $`[0,4/m]`$, then replace $`B_q(t)`$ by the mean $`g_m`$ at at most twice the resulting mean absolute error. This proves (7).

## 2. Stopped discrete split tree and stable transfer

We use the marked mass-tree conclusions established with complete elementary proof in the [near-one stationary proof](NEAR-ONE-STABLE.md): for an iid uniform mass-split tree started with mass one, write $`K_v=\min(U_v,1-U_v)`$, and give each node an independent negative mark $`B_v`$ of probability $`q`$. Stop the mass tree at the first mass $`\delta`$ or less on each branch. Write $`\mathcal I_\delta`$ and $`\partial_\delta`$ for its internal nodes and frontier, and $`T=\log(1/\delta)`$. For $`\delta=q^4`$, the same estimates as for its original choice $`q^2`$ give
```math
 \begin{gathered}
 \mathbb E\#\mathcal I_\delta\le2/\delta,\qquad
 -\sum_{\partial_\delta}m_v\log m_v=T+1/2+o_{\Pr}(1),\\
 \frac1q\sum_{\mathcal I_\delta} B_v m_vK_v
       -\left(\frac14+\frac12\log(2q/\delta)\right)
       \ \Longrightarrow\ \mathcal S .
 \end{gathered}
 \tag{8}
```
For clarity, these statements concern only the marked mass tree and use no permutation law. The size-biased tagged $`-\log`$ masses have independent rate-two exponential steps and renewal measure $`\delta_0+2\,dx`$; the overshoot average concentrates by conditioning on a fixed initial generation. For the compensated cuts, the exact compensator mean at starting mass $`m`$ is
$`m[1/4+(1/2)\log(\min(m,2q)/\delta)]`$ for $`m>\delta`$, zero otherwise, by the renewal integral and the density two of $`K`$ on $`(0,1/2)`$. The same integral gives the scaled compensated characteristic exponent $`\frac12\int (e^{itx}-1-itx\mathbf1_{x\le1})dx/x^2`$. Each subtree variance of the compensator and the compensated exponent's unmarked kernel sum is $`O(m^2)`$ by the depth martingale squared-increment bound; the expected sum of squared masses at depth $`j`$ is $`(2/3)^j`$. The cutoff error for a bounded kernel $`O(x^2)`$ at zero is $`O(\delta/q)`$ in expectation; these estimates prove (8) for either cutoff. We also use the tag identity that the expected frontier mass with $`m_v<2q^8`$ is $`O(q^8)`$ for this cutoff: its log mass is $`T+E_2`$ with $`E_2`$ rate two, and $`T=4\log(1/q)`$.

Couple the finite-size recursive tree to this mass tree. Start with count $`n_\varnothing=n`$; at a node of count $`k\ge2`$ let the left count be $`1+\lfloor(k-1)U_v\rfloor`$ and the right its complement, an exact uniform split into two positive counts. Below a count of one or zero artificially put both descendant counts zero if needed for comparison. Write $`x_v=n_v/n`$. The difference from the mass recursion is at most $`1/n`$ per step, so $`|x_v-m_v|\le |v|/n`$. Let $`D=\lceil q^{-5}\rceil+1`$. With probability $`1-O(q)`$ there are at most $`D-1`$ ideal internal nodes by (8), and all internal and frontier depths are at most $`D`$. There every ideal internal count exceeds one, since $`n\delta-D\to\infty`$. The ideal stopping line is then a genuine finite recursion cut, chosen entirely by split fractions above it. Denote this high-probability event by $`\mathcal E`$.

Normalize every local score by $`n g_n(q)`$, so the root output is $`L_{n,1-q}/(n g_n)`$. Telescope the sum/max recursion on the ideal stopping line: root output is the sum of its frontier scores minus the sum of the minima of the two child scores at marked internal vertices. Given the stopped split fractions, the frontier scores are independent with the specified size laws. Their conditional variance in total is at most $`C\sum_\partial x_v^2\le C(\delta+D/n)=o(q^2)`$ on $`\mathcal E`$; here $`C`$ is absolute for fixed $`c>0`$ since $`g_n\to b>0`$. Thus the frontier sum may be replaced by its conditional mean $`\sum_\partial x_v g_{n_v}/g_n`$ with error $`o_{\Pr}(q)`$.

For counts $`n_v\ge n q^8`$, (6) supplies uniformly its local ratio $`1+(q/2)\log(1/x_v)+o(q)`$. The total normalized mass of the smaller frontier counts on $`\mathcal E`$ is $`o_{\Pr}(q)`$: they have $`m_v<2q^8`$ for small $`q`$, and the expectation of that ideal mass is $`O(q^8)`$, with total mass discretization error at most $`D(D+1)/n`$. For them both $`g_{n_v}/g_n`$ and $`1+(q/2)\log(1/x_v)`$ are uniformly bounded because $`n_v\ge1`$ and $`q\log n`$ is bounded. Finally the entropy $`-\sum_\partial x_v\log x_v`$ differs from the ideal entropy by $`o(1)`$ on $`\mathcal E`$, using the modulus $`C u\log(e/u)`$ of $`x\mapsto -x\log x`$ and at most $`D+1`$ indices with individual error $`\le D/n`$. The frontier contribution is therefore
```math
 1+\frac q2(T+1/2)+o_{\Pr}(q).
 \tag{9}
```

Replace each marked minimum of the two child scores by $`B_v m_v K_v`$. On $`\mathcal E`$ the difference between continuous and discrete child masses summed over its internal nodes is $`O(D^2/n)=o(q)`$. For the rest, minimum is 1-Lipschitz in the sum of its coordinate errors. For a child of count $`k\ge n q^8`$, (6)–(7) give a uniform conditional mean error from its normalized score to its discrete mass bounded by that mass times
```math
 \eta_q=O\big(\sqrt{q\log(1/q)}+q\log(1/q)\big).
```
The condition on its count and the event that its parent is an ideal internal vertex of depth $`\le D`$ are measurable using the split fractions only through the parent, with the negative mark independent of the two fresh child scores. Consequently the mean marked error is bounded after dropping the global event $`\mathcal E`$ but restricting parent depths to $`\le D`$, which contains all the relevant nodes on $`\mathcal E`$. The expected sum of their discrete child masses is $`O(T)+O(D/(n\delta))`$, since $`\mathbb E\sum_{\mathcal I_\delta}\sum_i m_{vi}=1+2T`$ by the renewal identity. Any child of these parents of size below $`n q^8`$ is an ideal frontier vertex with $`m_v<2q^8`$; the expected total of these child masses up to depth $`D+1`$ is $`O(q^8)+O(D/(n\delta))`$. A constant multiple of the mass bounds its mean error. The total expected marked error is therefore at most $`O(q\eta_q T)+o(q)=o(q)`$. This proves the replacement in probability, also allowing the probability $`O(q)`$ of $`\mathcal E^c`$.

By (8)–(9), the root score equals
$`1+q(T/2+1/4)-\sum_{\mathcal I_\delta}B_v m_vK_v+o_{\Pr}(q)`$.
Subtracting the two deterministic terms gives $`\tfrac12\log(1/(2q))`$ at scale $`q`$, proving (1).

## 3. First-order finite-time mean, giving an explicit center

To prove the first line of (2) it remains to compute $`B_q(\log n)`$ to relative error $`o(q)`$. Let $`\ell=\log(1/q)`$. The crucial improvement over (3) is
```math
 h_q(t)=\frac12+\kappa q+o(q)
 \quad\text{uniformly for }3\ell\le t\le C_0/q .
 \tag{10}
```
We derive it by a finite-time characteristic equation, rather than assume that a stationary error bound is uniform as $`q\to0`$.

Let $`F_t(s)=\mathbb E e^{-sY_q(t)}`$, $`H_t(s)=\mathbb E e^{-s\max(Y_q(t),Y_q'(t))}`$, and $`F_*(s)=1/(1+s)`$, the transform of a unit exponential. With $`a_t=1-q h_q(t)`$, the one-split formula and the derivative of the deterministic normalization $`m_q(t)`$ give
```math
 \partial_t F_t+a_t s\partial_s F_t=F_t^2-F_t+q(H_t-F_t^2).
```
Set $`d_t=(F_t-F_*)/q`$. Because $`sF_*'=F_*^2-F_*`$, subtraction gives
```math
 \partial_t d_t+a_t s\partial_s d_t
  =(F_t+F_*-1)d_t + J_t(s),\qquad
 J_t=H_t-F_t^2+h_q(t)sF_*'(s).
 \tag{11}
```
Uniformly $`qt\le C_0`$ and $`0\le s\le1`$, $`J_t(s)=O_{C_0}(s^2)`$, by the uniform second moment of $`Y_q(t)`$ from the Yule count. Its linear coefficient cancels since the maximum has mean $`2-h_q(t)`$. At time zero $`d_0(s)=(e^{-s}-F_*(s))/q=O(s^2/q)`$.

The backward characteristic ending at $`s\in(0,1]`$ at time $`t`$ is $`s_v=s\exp(-\int_v^t a_w\,dw)`$. Along it the multiplicative coefficient in (11) is at most one. The initial term in variation of constants is at most $`C s^2 q^{-1} e^{-(1-2q)t}`$, vanishing uniformly for $`t\ge3\ell`$. The integrand at backward time $`u=t-v`$ is bounded by $`C s^2e^{-(1-2q)u}`$, which has uniformly integrable tails. For bounded $`u`$, as $`q\to0`$ one has $`s_v\to s e^{-u}`$ uniformly. In this region $`v\ge2\ell`$ for small $`q`$, so the same-tree estimate and the normalized-count exponential comparison give $`F_v\to F_*`$ and $`H_v\to H_*(s)=2/((1+s)(2+s))`$ uniformly on the needed range, and $`h_q(v)\to1/2`$, all uniformly for $`t\ge3\ell,qt\le C_0`$. Thus the integral in (11) converges uniformly in that time interval to
```math
 D(s)=\int_0^s \frac{J_*(x)}x
    \exp\left(\int_x^s\frac{2F_*(u)-1}{u}\,du\right)dx ,
 \qquad
 J_*(x)=-\frac{x^2}{2(1+x)^2(2+x)}.
```
The homogeneous integrating factor is $`s/(1+s)^2`$. Direct integration gives
$`D(s)=-s\log(1+s/2)/(2(1+s)^2)`$, in particular $`D(1)=-\log(3/2)/8`$.

If $`\Delta_t(x)=\Pr(Y_q(t)>x)-e^{-x}`$, the same-tree comparison gives $`\int|\Delta_t|=O(q\ell)`$ from $`t=2\ell`$ onwards in the indicated region. Monotonicity of the first survival and the unit Lipschitz bound of the second give $`\sup|\Delta_t|\le2(\int|\Delta_t|)^{1/2}`$: a discrepancy $`>\eta`$ persists at least $`\eta/2`$ on an interval of length $`\eta/2`$ just to the appropriate side. Hence $`\int\Delta_t^2=O((q\ell)^{3/2})=o(q)`$. The identity
```math
 h_q(t)=\frac12-2(F_t(1)-1/2)+\int_0^\infty\Delta_t(x)^2dx
```
and the above uniform limit of $`d_t(1)`$ prove (10).

For $`0\le t\le3\ell`$, use the same-tree comparison with top duration $`s=t`$, so both kinds of frontier weights equal one. Its last error term is now zero, giving $`\mathbb E|Y_q(t)-e^{-t}N(t)|\le2qt`$. The unit-mean geometric count has expected pairwise minimum $`h_0(t)=1/(2-e^{-t})`$; thus $`|h_q(t)-h_0(t)|\le4qt`$. The integral of this error on the early interval is $`O(q\ell^2)=o(1)`$, and
$`\int_0^\infty(h_0(t)-1/2)dt=\tfrac12\log2`$.
Integrate $`(\log B_q)'=-q h_q`$, separating the early interval and (10), to obtain
```math
 \log B_q(\log n)
  =-\frac{c_n}{2}
     -q\left(\frac12\log2+\kappa c_n\right)+o(q).
```
Combining with (5) gives the first line of (2), and (1) then gives its second line. This uses no stationary convergence estimate at a rate uniform in $`q`$.

## Scope and closest context

This is for the [Féray–Rivera-Lopez recursive model](https://arxiv.org/abs/2306.04278). The analogous one-stable correction for ordinary supercritical random-recursive-tree root clusters at deletion probability $`c/\log n`$ is [Schweinsberg's result restated by Bertoin, Theorem 1](https://arxiv.org/pdf/1305.4762#page=3); [Berzunza Ojeda–Cai–Holmgren, Theorems 1.10–1.11](https://alea.impa.br/articles/v19/19-26.pdf#page=7) treat root clusters in a broad split-tree family. Those delete bonds to obtain a root component, whereas at a negative recursive-permutation split one maximizes over the two child scores. Their constants and observables do not give (1) or (2). The proof above uses the exact discrete split law, a local de-Poissonized ratio, and the marked mass-tree limit to transfer rather than claiming equality with a percolation cluster. Bounded targeted searches found no exact earlier recursive LIS counterpart.
