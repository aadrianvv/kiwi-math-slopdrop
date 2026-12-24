# A single moving average need not be unimodal

[Cooper, Random Linear Extensions of Grids, §6, p. 11](https://arxiv.org/pdf/math/0602509#page=11) asks whether the number of available next elements in a uniform grid extension is unimodal with high probability after convolution with a short interval. We propose a negative answer in general. This proof uses squares of growing side length, distinct from the high-dimensional setting of the other grid theorem.

Let $N=m^2$, and write $p_k$ for the number of minimal remaining elements in a uniform extension of $[m]^2$ after $k$ terms. For **every deterministic** choice $1\le W=W(m)=o(N)$ there is an absolute $c>0$ such that, for all large $m$,
$$
 \Pr\left(\left(\sum_{j=0}^{W-1}p_{k+j}\right)_{1\le k\le N-W+1}
     \text{ is unimodal}\right)\le1-c .
$$
Here unimodal permits ties. Only windows strictly inside the index range will be used. The result does not concern choosing a width after seeing the extension. It suffices to find a negative value of $D_k=p_{k+W}-p_k$ followed by a positive one.

## 1. Typical bulk shapes have both kinds of moves

The prefix of size $k$ is a Young diagram $\lambda$ in an $m$ by $m$ square. Encode it by particles at
$$
 x_i=\lambda_i+m-i\quad(1\le i\le m),\qquad 0\le x_i\le L=2m-1.
$$
Write $X$ for the occupied set. Adding one box moves a particle at $x$ one site to the right into a vacancy. Thus $p_k$ counts occurrences of $10$ in the binary string of length $2m$. A move at $x$ changes this count by
$$
 -1+\mathbf1_{x-1\in X}+\mathbf1_{x+1<L,\ x+2\notin X}
$$
where out-of-range sites are excluded. In particular interior patterns $1100$ and $0101$ on $x-1,\ldots,x+2$ give changes $+1$ and $-1$ respectively.

For every fixed $0<a<1/2$, with probability tending to one **simultaneously** at all $aN\le k\le(1-a)N$ there are at least $c_a m$ sites of each of these types in $[L/3,2L/3]$, for a constant $c_a>0$. We justify this using the classical Krawtchouk ensemble.

First take $k$ random with law $\operatorname{Bin}(N,t)$, independently of the extension. The number of extensions to a given shape is $k!\,\Delta(X)/\prod_{x\in X}x!$ by the hook length formula, where $\Delta$ is the positive Vandermonde product. The completions have the same formula on the rotated complementary shape with particle set $L-X$. Hence the mixed distribution of $X$ is proportional to
$$
 \Delta(X)^2\prod_{x\in X}\binom Lx t^x(1-t)^{L-x}.
$$
This is a projection determinantal process on the sites. Indeed orthonormalize the polynomials of degrees $0,\ldots,m-1$ for the binomial mass and multiply by the square root of that mass. The displayed probabilities are squared minors of this orthonormal system by the Vandermonde formula, normalized by Cauchy–Binet. Its projection kernel is the spectral projection onto eigenvalues below $1/2$ of the symmetric tridiagonal matrix with entries
$$
 J_{xx}=\frac{t(L-x)+(1-t)x}{L},\qquad
 J_{x,x+1}=-\frac{\sqrt{t(1-t)(L-x)(x+1)}}{L}.
$$
To see this conjugate by the square root of the binomial mass. The resulting operator on polynomials is
$$
 f\mapsto [t(L-x)(f(x)-f(x+1))+(1-t)x(f(x)-f(x-1))]/L.
$$
It is triangular by degree with eigenvalues $j/L$, $0\le j\le L$.

For any sequence $x/L\to1/2$ and $t\to t_0\in[a,1-a]$, the entries of the kernel on the four sites converge to the Fourier projection on $\{\theta:\cos\theta>0\}$ on the integer line. Indeed powers of $J$ converge there entrywise to those of the translation-invariant matrix with symbol $1/2-\sqrt{t_0(1-t_0)}\cos\theta$, by finite propagation. Polynomial approximation gives the same for continuous functions on $[0,1]$. For the spectral cut use weak convergence of the spectral measures on finitely supported vectors and polarization, since the limiting measures have no atom at $1/2$. The limiting four-site compression and its complement are positive definite, since a nonzero trigonometric polynomial cannot vanish on an arc. Every prescribed pattern thus has strictly positive probability. Indeed for a kernel $K$ on the four sites the probability generating polynomial is $\det(I-K+K\operatorname{diag}(z))$ by the inclusion probabilities. At the limit all coefficients are positive by factoring out $I-K$ and using the positive principal minors of $(I-K)^{-1}K$.

By compactness this gives a uniform positive probability for both patterns for all large $m$ on a sufficiently small fixed neighborhood of $x/L=1/2$ and $a\le t\le1-a$. Each pattern count changes by at most four per site flip. [Pemantle–Peres, Proposition 2.2 and Theorem 3.1](https://arxiv.org/abs/1108.0687) for homogeneous determinantal measures therefore gives a lower-tail failure probability $\exp(-\Omega_a(m))$. For each desired $k$ set $t=k/N$ and condition on the binomial draw equaling $k$, an event of probability at least $1/(N+1)$ by the mode. A union bound proves the simultaneous assertion.

## 2. Short blocks contain many freely movable steps of either sign

Given the prefix, the next legal move at $x$ has probability
$$
 \frac{L-x}{N-k}\prod_{y\in X\setminus\{x\}}\left(1+\frac1{x-y}\right),                \tag{1}
$$
by the ratio of the two completion counts. Put $H_X(x)=\sum_{y\in X,\ y\ne x}1/(x-y)$. The log product in (1) is $H_X(x)+O(1)$ uniformly, since the term with $y=x+1$ is absent and the squared reciprocal differences sum to a bounded constant. Also $\sum_{x\in\mathbb Z}|H_X(x)|^2\le\pi^2 m$ by Parseval, since the convolution kernel $1/j$ for $j\ne0$ has Fourier multiplier of absolute value at most $\pi$ by the Fourier series of the sawtooth function.

On each of the typical bulk states in §1, each sign thus has at least $c_a m/2$ sites in the middle third with $|H_X(x)|\le C_a$, for sufficiently large $C_a$. Each has transition probability at least $c'_a/m$. Mark moves of either sign with these site and transform bounds provided their starting site is more than two from every earlier move's starting site in the current block. For blocks of length $O(\log m)$ the forbidden neighborhoods exclude only $O(\log m)$ sites. Therefore the conditional probability of marking each sign is at least a constant $b>0$ at every typical state. In a block of length $B$, the probability of fewer than $bB/2$ such marks of either specified sign while all states are typical is $\exp(-\Omega_a(B))$, by bounded martingale differences, counting atypical steps automatically as marks for this estimate.

Some marks may be spoiled by later moves within distance two of them in the block. The conditional probability of any such move is $O_a((B+1)^C/m)$ at each step for an absolute $C$. Indeed for every previously marked $x$ the transform at any site within two of $x$ was bounded at the time of marking, by the summability of the absolute differences of two neighboring translates of the kernel. Changing at most $2B$ occupation bits changes any transform by $O(\log(B+1))$ by the harmonic sum. Now use (1) and sum over $O(B)$ sites. Each spoiling step affects at most five marks since their starting sites are distinct. A union bound over subsets of steps shows that losing $bB/4$ marks has probability at most $2^B (C_a(B+1)^C/m)^{bB/20}$ for large $m$.

Take $B_0=\lceil C_0\log m\rceil$ with $C_0$ sufficiently large. With probability tending to one, **every** block of length $B_0\le B\le6B_0$ in the bulk has at least $\gamma B$ isolated steps of each sign, for fixed $\gamma>0$. This follows by the preceding estimates and a union bound, using §1. A step is isolated if every other step in the block starts more than two sites from its starting site.

This property of a block is determined by its two endpoint shapes. The multiplicity of starts at $x$ equals the decrease in the number of particles at or to the left of $x$. For an isolated start the four sites determining its sign are unchanged by every other move in that block, since each move at distance at least three changes only its start and the next site. The initial pattern at the isolated site thus determines its sign, including at the boundary with the convention in §1. The isolated steps can therefore be placed anywhere in any order, with no change in legality or in the signs of any other steps. Conditional on the endpoint shapes of disjoint consecutive blocks their interiors are independent uniform paths between endpoints, by counting concatenations. Even after fixing the relative order of nonisolated moves, the isolated steps occupy a uniform subset of the slots in uniform order. Hence the signs in this last random shuffle have at least $\gamma B$ freely movable copies of each of $+1,-1$.

## 3. Large widths

Choose once and for all a small absolute $a>0$. At $k=\lfloor N/2\rfloor$ there are at least $c_*m$ pits with high probability by §1 with parameter $1/4$. At times within $3aN$ of either end we have fewer than $c_*m/2$ pits if $a$ is small enough. Indeed a shape with $j$ distinct positive row lengths has at least $j(j+1)/2$ boxes and at most $j+1$ addable corners. Near the end use the rotated complementary shape and its removable corners. Use this $a$ for the bulk in §2.

Suppose $W\ge2B_0$. Divide the steps in a period of length $W$ into blocks with lengths between $B_0$ and $2B_0$, repeating periodically so the middle time $\lfloor N/2\rfloor$ is a boundary. Only use whole periods in the bulk. Because $W=o(N)$ there are boundaries congruent to the middle time within $3aN$ of either end, with entire intervening periods in the bulk. Along these congruent boundaries, some $D_k$ is positive before the middle and some later $D_k$ is negative. In the full sequence of intervening block boundaries there is consequently a consecutive pair $u,u+B$ with $D_u>0$ and $D_{u+B}\le0$. Choose such a pair using only the boundary shapes. Require only the middle pit bound and the isolation counts for this chosen partition. These are functions of the boundary shapes. We do not condition on any estimates for intermediate states or on isolation counts for overlapping blocks.

Conditional on these shapes and on the orders of the nonisolated moves, $D_{u+j}$ changes by the difference of the two increments in the independent shuffled blocks starting at $u$ and $u+W$, each of length $B$. Each change has absolute value at most two. We show that with probability bounded below this path has a negative value followed by a positive one.

Scan from the left until the value is at most one, or from the right until it is at least minus one. In at least one of these two procedures the stopping value is reached in at most $\lceil B/2\rceil$ steps, as is seen by inspecting the middle value. At a stop the value lies in $[-1,1]$ by the step bound, including stops at the endpoints. Choose a direction in which the chance of such an early stop is at least $1/2$. With probability $1-o(1)$ the unexposed part after the first $\lceil B/2\rceil$ slots contains at least $\gamma B/4$ isolated moves of each sign in both blocks, by the hypergeometric variance bound. Thus with probability at least $1/2-o(1)$ there is an early stop with that many copies still present **at the stop**. Given this stopping history, the next three differences can be prescribed as $-2,+2,+2$ in a forward scan, or $+2,-2,-2$ in a backward scan, with probability bounded below by a fixed positive number. Each prescription merely requests a specified isolated sign on each side, and the remaining shuffle is uniform. Both produce the asserted reversal in chronological order. This proves the required bound in this case.

## 4. Small widths

Now suppose $W<2B_0$. Divide the bulk into consecutive blocks of length $B=W\lceil4B_0/W\rceil$, dropping any last partial block. This is a multiple of $W$ between $4B_0$ and $6B_0$. Again condition on the boundary shapes satisfying the isolation property for the chosen partition and the relative orders of nonisolated moves. In each of two successive halves of this list there are $\Theta(N/B)$ blocks.

If $W\le C_1\log B$, for a large fixed constant $C_1$, the probability that the first $W$ slots in any block are all isolated steps of a prescribed sign is at least $(\gamma/2)^W$, bounded below by an inverse polynomial in $B$. Hence with probability tending to one some block of the first half has all negatives there, and some block of the second half has all positives, by independence. Their initial windows give the desired reversal.

For larger $W$, call a block nonpositive if the net change of $p$ over the whole block is at most zero. If there are $J$ blocks in the first half, at least $(J-m)/(B+1)$ are nonpositive. Indeed each positive block has change at least one, each other block at least $-B$, and the total change is at most $m$ since there are at most $m$ pits. Likewise the second half contains at least this order of magnitude of nonnegative blocks. The lower bounds are $\Omega(N/B^2)$.

In a nonpositive block first reveal the slots of the isolated moves, leaving their order random. With probability at least $1/2$ each of the $B/W$ successive disjoint windows of length $W$ contains at least one such slot. Indeed each has probability at most $(1-\gamma)^W$ of containing none and $C_1$ can be chosen sufficiently large. Each contains fewer than the full number of isolated slots since there are at least two windows. The sum of the expected changes over the windows is nonpositive. Pick a window with expected change at most zero. Its change is a nonconstant integer variable, because the isolated signs include both signs and the window contains a proper nonempty sample of them. More quantitatively, its conditional probability of a negative change is at least $c_1/B$ for some constant $c_1>0$. To see this, choose one isolated slot inside and one outside. They receive opposite signs with probability at least $2\gamma^2$. Swapping them preserves the law and changes the window sum by two on that event. Thus the probability of a nonzero sum is at least $\gamma^2$. Its mean is nonpositive and its magnitude is bounded by $B$, giving the claim. Reversing signs gives the same estimate for a positive change in a nonnegative block.

Independence across blocks now yields a negative $D_k$ in the first half followed by a positive $D_k$ in the second with probability tending to one. This completes the proof. $\square$
