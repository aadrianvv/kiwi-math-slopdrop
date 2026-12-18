# Exact separation for continuous-time random transpositions

Research manuscript; internally proof-checked, not externally refereed. Put one rate-one exponential clock on each unordered pair of positions of \(S_n\), \(n\ge2\), and start at the identity. Then at every time \(\theta\ge0\) a full \(n\)-cycle minimizes the probability of an individual permutation. The exact separation distance is
\[
\boxed{\displaystyle \operatorname{sep}_n(\theta)=1-(1-e^{-n\theta})^{n-1}.}
\tag{1}
\]
There is an explicit finite-state strong stationary dual on block-size partitions, having this exact absorption tail. For the discrete chain that holds with fixed probability \(p\ge1/2\) and otherwise transposes a uniform unordered pair, the same minimizer statement holds at every step, and the exact separation law is an ordinary coupon-collector tail given in §3.

**Primary questions.** Megan Bernstein, [*Likelihood orders for the \(p\)-cycle walks on the symmetric group*](https://doi.org/10.37236/7373), Electronic Journal of Combinatorics **25** (2018), #P1.25, [after Theorem 4, p. 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i1p25/pdf/#page=3), asks a related intervening-time question in discrete time, with pure transpositions restricted to the accessible parity. We do **not** claim that discrete pure-walk assertion, the full cycle-lexicographic order, or the standard weakly lazy \(p=1/n\) separation profile here. The exact continuous-time minimizer is [Question 5.2 of *Every cutoff profile is possible*, EJP 31 (2026), p. 15](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-31/issue-none/Every-cutoff-profile-is-possible/10.1214/26-EJP1541.pdf#page=15), and (1) gives its Conjecture 5.3 in continuous time. The hook-character evaluation at an \(n\)-cycle is already recalled there. Graham White [arXiv:1910.00770](https://arxiv.org/abs/1910.00770) proves separation cutoff with a different strong stationary construction and an \(O(n)\) window, not the exact profile or minimizer. Targeted searches of these exact questions did not locate this subgroup dual or the resulting formula as a separation identity; this is not a priority certification.

## 1. The two-block identity

Use matrices acting on the right on probability rows. On \(S_m\) let \(L_m=\sum_{\tau}(R_\tau-I)\), over all unordered transpositions \(\tau\), where \(R_\tau\) multiplies a permutation on the right. For \(0\le a\le m/2\) let \(V_a\) be the probability measure obtained by choosing a uniform \(a\)-subset \(A\), then using independent uniform permutations of \(A\) and its complement, and put \(b=m-a\). This convention also applies to \(a=b\): choosing the complementary block instead gives the same uniform subgroup measure. Let
\[
F_a(\sigma)=\#\{A\subseteq[m]:|A|=a,\ \sigma A=A\}.
\]
As \(\binom ma a!b!=m!\), the probability of \(\sigma\) under \(V_a\) is \(F_a(\sigma)/m!\). For \(a=0\) this is the uniform law on \(S_m\).

For \(a\ge1\),
\[
\boxed{\displaystyle V_a L_m=-a(m-a+1)V_a+\sum_{i=0}^{a-1}(m-2i)V_i .}
\tag{2}
\]
To prove this, fix an \(a\)-set \(A\). If \(\sigma A=A\), exactly \(ab\) transpositions cause \(\sigma\tau A\ne A\). If \(\sigma A\ne A\), a transposition can make \(\sigma\tau A=A\) precisely when \(A\) and \(\sigma^{-1}A\) differ by exchanging one element, and then that transposition is unique. This is equivalent to the membership indicator of \(A\) changing value exactly twice in all directed cycles of \(\sigma\), once in each direction; hence \(A\) intersects exactly one cycle in a nonempty proper contiguous arc, and takes each other cycle wholly or not at all.

For the cycle lengths \(\ell_1,\ldots,\ell_j\) of \(\sigma\), write \(D(z)=\prod_{r=1}^j(1+z^{\ell_r})=\sum_i F_i(\sigma)z^i\), using the combinatorial definition of \(F_i\) also for \(i>m/2\). If \(H_a\) counts the \(a\)-sets with that one defective cycle, then the number of arcs of each permissible length on an \(\ell\)-cycle is \(\ell\). Thus
\[
\sum_a H_a z^a
=\sum_{r=1}^{j}\ell_r(z+\cdots+z^{\ell_r-1})\!\!\prod_{s\ne r}(1+z^{\ell_s})
=\frac{m zD(z)-(1+z)zD'(z)}{1-z}.
\]
The coefficient at \(a\) is \(\sum_{i<a}(m-2i)F_i-aF_a\). Summing the loss \(-abF_a\) and this gain, and normalizing by \(m!\), proves (2). Its positive coefficients sum to \(a(m-a+1)\).

## 2. An invariant subgroup mixture and the exact minimizer

For an integer partition \(\lambda=(b_1,\ldots,b_r)\) of \(n\), let \(V_\lambda\) be the probability row on \(S_n\) obtained by uniformly partitioning the \(n\) labels into blocks of the specified sizes and independently shuffling uniformly within each block. Equivalently, label the \(r\) block slots, choose a uniform ordered set partition with these sizes, then forget its order. Repeated sizes give exactly the same weighting under both definitions. We have the intertwining
\[
G\Lambda=\Lambda L_n,\qquad \Lambda(\lambda,\cdot)=V_\lambda.
\tag{3}
\]
Here \(G\) is the Markov generator on integer partitions with the following explicit rules: for each unordered pair of block slots of sizes \(a\le b\), set \(m=a+b\); replace the pair by \((i,m-i)\) at rate \(m-2i\) for \(0\le i<a\), omitting the zero block if \(i=0\). Rates for the same resulting size partition are added, and the diagonal is minus the total outward rate.

Indeed, for any fixed ordered partition, transpositions within a block leave its uniform shuffle measure invariant. For each chosen pair of slots, restrict the transposition sum minus identities to pairs crossing those two blocks. Conditional on the union of the two blocks and all other blocks, the pair is a uniform split of this union into its two original sizes. Since the within-block generators vanish for every such split, its averaged contribution agrees precisely with the left side of (2) on the union times the other blocks' unchanged shuffle laws. A positive \(V_i\) from (2) repartitions this union uniformly at sizes \(i,m-i\). The resulting random partition is exchangeable under relabelling all \(n\) labels, and all partitions of its stated new size type are in one orbit. Its law after forgetting slot labels is therefore exactly the uniform partition of this type. This works also for equal sizes and \(i=0\). Summing gives (3).

Start the \(G\)-chain \(\mathcal P_\theta\) at the partition of \(n\) singletons, whose \(\Lambda\)-row is the identity point mass. Exponentiating (3) shows that
\[
\mathbb P(X_\theta=\sigma)=\sum_{\lambda}\mathbb P(\mathcal P_\theta=\lambda)\,V_\lambda(\sigma).
\tag{4}
\]
If \(\gamma\) is an \(n\)-cycle, its support cannot fit into a proper invariant partition, so every term except \(\lambda=(n)\) vanishes at \(\gamma\). Since \(V_{(n)}\) is uniform on \(S_n\), (4) gives both
\[
\min_{\sigma} n!\,\mathbb P(X_\theta=\sigma)=n!\,\mathbb P(X_\theta=\gamma)=\mathbb P(\mathcal P_\theta=(n)).
\tag{5}
\]
When \(\theta>0\), the minimizing permutations are precisely the full cycles. In fact, a permutation with two or more cycles preserves some nonempty proper subset of labels. The corresponding two-block size partition has positive dual mass at every positive time: successively merge pairs of singleton-derived blocks entirely within the two desired blocks (each merger is an \(i=0\) transition with positive rate), then stay at that two-block partition. Its subgroup row gives the permutation strictly positive extra mass in (4).

The rightmost expression is an absorption CDF. Its value follows from the classical hook computation: in character inversion at an \(n\)-cycle only \((n-j,1^j)\), \(0\le j\le n-1\), contribute. Their dimensions and character values at \(\gamma\) are \(\binom{n-1}{j}\) and \((-1)^j\). The transposition sum acts by the sum of contents, which for the hook is \(\binom n2-nj\); hence \(L_n\) acts by \(-nj\). Consequently the middle expression in (5) is
\[
\sum_{j=0}^{n-1}(-1)^j\binom{n-1}{j}e^{-nj\theta}=(1-e^{-n\theta})^{n-1}.
\]
This proves (1).

For an explicit strong stationary time, uniformize both generators at a common rate \(C\ge 2\binom n2\), using \(Q=I+G/C\) and \(P=I+L_n/C\). Indeed a block pair contributes \(a(b+1)\le2ab\), and the sum of \(ab\) over block pairs is at most \(\binom n2\). At uniformization steps a joint update may sample \(\sigma'\) from \(P(\sigma,\cdot)\), then \(\lambda'\) with probabilities
\[
\frac{Q(\lambda,\lambda')\Lambda(\lambda',\sigma')}{(\Lambda P)(\lambda,\sigma')}.
\]
The denominator equals the corresponding sum by (3); zero-denominator pairs occur with probability zero under the conditional \(\Lambda\)-law. By induction given the full dual history the current shuffle has row \(\Lambda\) at the current dual state: from this law, summing over the old shuffle gives joint conditional probabilities \(Q(\lambda,\lambda')\Lambda(\lambda',\sigma')\). The uniformization clock is independent of the discrete joint chain. At the first hit of \((n)\), the shuffle is therefore uniform independently of its stopping time. Equation (5) gives the exact tail, equal to separation; equivalently the time has the distribution of the maximum of \(n-1\) independent exponential clocks of rate \(n\).

## 3. Exact lazy discrete law and the profile

Let \(M=\binom n2\). Prescribing transposition probability \(q=1-p\in(0,1/2]\) gives the kernel \(I+(q/M)L_n\); by the same diagonal bound, \(I+(q/M)G\) is stochastic. The argument of (4)–(5) now applies at every integer step. The \(n\)-cycle likelihood at step \(k\) is
\[
\sum_{j=0}^{n-1}(-1)^j\binom{n-1}{j}\left(1-\frac{2 q j}{n-1}\right)^k.
\tag{6}
\]
This is exactly the probability of seeing all \(n-1\) coupons by \(k\) iid draws, if each particular coupon has per-draw probability \(2q/(n-1)\) and a null draw has probability \(1-2q\), by inclusion-exclusion. The separation is one minus (6). For \(p=1\) the walk simply holds.

Finally, if the continuous-time chain is normalized to one transposition per time unit in expectation, its time \(t\) corresponds to \(\theta=t/M\). At \(t_n=\tfrac12 n(\log n+c)\) we have \((n-1)e^{-n t_n/M}\to e^{-c}\); (1) gives the Gumbel separation profile \(1-e^{-e^{-c}}\). The fixed-\(q\) discrete analogue follows at \(k_n=\left\lfloor\frac{n-1}{2q}(\log(n-1)+c)\right\rfloor\), either by (6) and the coupon limit or by the factorial moments of its number of missing coupons: for fixed \(j\), \((n-1)_j(1-2qj/(n-1))^{k_n}\to e^{-cj}\). These statements do not remove the genuine parity/weak-laziness issue outside \(q\le1/2\).