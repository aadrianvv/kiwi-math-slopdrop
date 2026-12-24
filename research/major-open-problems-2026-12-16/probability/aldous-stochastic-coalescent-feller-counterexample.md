# A smooth positive kernel with no Feller stochastic coalescent

17 December 2026. Research draft, independently proof-checked.

## 1. Exact target

Let \(\mathcal S_1\) be the space of decreasing nonnegative mass sequences having sum one, equipped with the \(\ell^1\) metric. A finite state is padded with zeros. For a nonnegative symmetric kernel \(K:(0,1)^2\to[0,\infty)\), the finite-state stochastic coalescent merges each unordered pair of **positive** masses \(x,y\) at rate \(K(x,y)\), replacing them by \(x+y\) and resorting. This is the unit-mass process with pair rate \(K\), not the finite-particle convention with a separate population-size factor.

Aldous asks for a stochastic coalescent that is Feller on \(\mathcal S_1\) under the sole assumption that \(K\) is symmetric and continuous on the open square. This is §5.4, p. 37, Open Problem 6 in the [published Bernoulli review (1999), DOI 10.2307/3318611](https://doi.org/10.2307/3318611), and §5.4, p. 43, Open Problem 13 in the [author-hosted preprint](https://www.stat.berkeley.edu/users/aldous/Papers/me78.pdf#page=43); the assumption is (47) in the preprint. In his [1998 ICM article, §2, p. 206](https://ems.press/content/book-chapter-files/27235#page=2), Aldous additionally suggests that continuity and strict positivity should suffice. There is no assumption of boundedness near the origin, homogeneity, or continuous extension to the closed square in the stated problem. Here Feller means weak continuity of the law at each fixed time as a function of the initial state.

**Theorem.** There is a symmetric, strictly positive \(C^\infty\) kernel on \((0,\infty)^2\) for which the finite stochastic coalescent laws do not admit a Feller extension to \(\mathcal S_1\). In fact two finite approximations to the same infinite unit-mass state keep a positive gap in expected largest mass at time 3. They also converge to that state in \(\ell^2\) (and coordinatewise), and largest mass remains a bounded continuous observable on the usual larger spaces of decreasing mass partitions of sum at most one. Thus allowing dust or using those topologies does not remove the obstruction. A nonnegative version of the example is homogeneous of degree \(-1\).

## 2. A frozen tail and an active tail

Put
\[
r_j=2\,3^{-j},\qquad s_j=\sum_{i\ge j}r_i=3^{1-j}.
\]
The infinite state \(r=(r_j)_{j\ge1}\) has sum one. For \(N\ge1\) take two finite states
\[
A_N=(r_1,\ldots,r_N,s_{N+1}/2,s_{N+1}/2),
\qquad
B_N=(r_1,\ldots,r_N,s_{N+1}).
\]
They are already decreasing. Both agree with \(r\) in its first \(N\) entries, and each has \(\ell^1\) error at most \(2s_{N+1}\) because both tails have total mass \(s_{N+1}\).

Take an even nonnegative smooth \(\phi\) supported on the two open intervals obtained from \((\log(3/2),\log(5/2))\) by reflection, with \(\phi(\log 2)=1\), and set
\[
K_*(x,y)=\frac{\phi(\log(x/y))}{x+y}.
\]
At \(A_N\) all ratios of a larger to a smaller mass are 1, powers of 3 at least 3, or values \(4\cdot3^k\) with \(k\ge0\). All rates vanish, so \(A_N\) is absorbing.

At the active stage \(j\), the state is \((r_1,\ldots,r_j,s_{j+1})\). The sole permitted pair is \(r_j,s_{j+1}\), of ratio 2. All raw-to-raw ratios are powers of 3, and raw-to-tail ratios for earlier raw entries are \(2\cdot3^k\), \(k\ge1\). The merger replaces the pair by \(s_j\), giving stage \(j-1\), or the one-block state when \(j=1\). It has rate \(1/s_j=3^{j-1}\). The finite absorption time from \(B_N\) therefore has mean
\[
\sum_{j=1}^N s_j\le \frac32.
\]
By Markov's inequality, absorption by time 3 has probability at least \(1/2\), uniformly in \(N\).

## 3. Strict positivity and incompatible finite laws

Set \(K(x,y)=K_*(x,y)+xy/10\). On every finite unit-mass state the total rate of the added mergers is at most \(1/20\), because
\[
\sum_{i<j}\frac{x_ix_j}{10}=\frac{1-\sum_i x_i^2}{20}\le\frac1{20}.
\]
Construct the \(K\)-process by using the \(K_*\) evolution between ticks of an independent rate-\(1/20\) Poisson clock. At each tick accept a given unordered pair with probability \(2x_i x_j\) and make no merger with the remaining probability. This realizes precisely the extra rates. In particular, conditional on no ticks through time 3 the process has its original \(K_*\) law, and the no-tick probability is \(u=e^{-3/20}\).

Write \(F(x)=x_1\). A merger never lowers \(F\); for either initial state it stays in \([2/3,1]\). From \(A_N\) it can increase over \(2/3\) only if a background tick occurs, so
\[
\mathbb E_{A_N}F(X_3)\le \frac23+\frac{1-u}{3}.
\]
From \(B_N\), the no-tick event and original absorption have joint probability at least \(u/2\), so
\[
\mathbb E_{B_N}F(X_3)\ge \frac23+\frac{u}{6}.
\]
These two intervals are strictly separated since \(u>2/3\), e.g. by \(e^{-3/20}\ge 17/20\). Continuity at \(r\) of \(\mathbb E_xF(X_3)\), required by any claimed Feller extension and agreement with the finite laws, is impossible. The example imposes no condition at the origin and does not contradict theorems requiring additional boundary control.

One may even take \(K\) real analytic on the positive quadrant. For this refinement replace the smooth bump by the even analytic function obtained by dividing
\[
\sin^2\!\left(\frac{\pi z}{\log3}\right)
\prod_{\sigma=\pm1}
\sin^2\!\left(\frac{\pi(z-\sigma\log4)}{\log3}\right)
\left[
\frac{\sin(\pi(z-\sigma\log2)/\log3)}{z-\sigma\log2}
\right]^2
\]
by its value at \(z=\log2\). The removable quotients are interpreted analytically. Its value there is positive because none of \(2,4,8\) is an integral power of 3. It vanishes at all the unwanted values needed above: all integer multiples of \(\log3\), all \(\pm\log4+k\log3\), and all \(\pm\log2+k\log3\) for nonzero integers \(k\) on the corresponding shifted grid. The same finite-state proof applies.

## 4. Prior and scope

Aldous's ICM survey and Bernoulli review credit Evans–Pitman's Feller theorem with stronger Lipschitz assumptions, including \(K(0,0)=0\) in the Bernoulli formulation. [Fournier, *On some stochastic coalescents* (2006), Corollary 2.5](https://link.springer.com/content/pdf/10.1007/s00440-005-0492-x.pdf#page=2) explicitly gives a partial positive answer under additional kernel and state-space controls. [Norris (1999), §3](https://arxiv.org/pdf/math/9801145#page=13) gives nonuniqueness for the deterministic Smoluchowski equation, likewise using arbitrarily high levels to influence a finite coordinate, but with a different model, mechanism and kernel. That is not a failure of the stochastic finite-state Feller extension on ranked unit mass. The counterexample here tests directly the weak continuity of the finite transition law; it neither assumes nor rules out construction of a non-Feller infinite process. A targeted primary-literature search did not locate this precise stochastic counterexample; that search is not proof of priority.
