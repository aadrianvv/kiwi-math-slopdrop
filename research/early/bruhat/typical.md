# A typical principal ideal is exponentially smaller on the squared logarithm scale

Continue the notation and results of [the four-corner comparison](PROOF.md). For a uniform random permutation $\sigma$ set
$$
q_n(\sigma)=\frac{|\{\pi\in S_n:\pi\le_B\sigma\}|}{n!}.
$$
There is a constant $\psi_{\rm typ}>\psi$ such that
$$
\frac{-\log q_n(\sigma)}{\log^2 n}\ \longrightarrow\ \psi_{\rm typ}
\quad\text{in probability}.
$$
In particular the mean is exponentially larger on this scale than the typical fraction. This is a separate distributional consequence of the comparability problem.

## The Gaussian constant

For independent copies $X,Y$ of the stationary Gaussian field of the comparison proof, write $q_E(Y)=\Pr_X(X\ge Y\text{ on }E)$ and $H(E)=\mathbb E[-\log q_E(Y)]$. Positive association of $X$ gives subadditivity of $H$ under union. Its unit square cost is finite. Indeed regress $X$ on one corner. With constant positive probability the independent residual stays bounded on the square, and all regression coefficients are bounded below by a positive constant. Thus the log cost is $O(1+\sup|Y|^2)$ there. The square covering and two-triangle argument now gives
$$
\rho_{\rm typ}=\inf_{a>0} H([0,a]^2)/a^2,\qquad
H(\Delta_L)\sim \rho_{\rm typ}L^2/2.
$$
For the upper bound cover by translates of fixed squares, and for the lower bound partition the square into two congruent triangles. Jensen gives $\rho_{\rm typ}\ge\rho>0$. Define $\psi_{\rm typ}=2\rho_{\rm typ}$.

These costs concentrate. On any finite grid the function
$\sqrt{-\log q_E(Y)}$ is $1/\sqrt 2$-Lipschitz in the standard normal coordinates generating $Y$. Indeed a shift by a vector of norm $r$ in those coordinates translates the event in the standard normal coordinates generating $X$ by the same vector. For an event of Gaussian probability $p$, its shifted log probability is at least $\log p-r\sqrt{2\log(1/p)}-r^2/2$ by Jensen on the event and the Gaussian exponential moment bound. Reverse the shift as well. Gaussian Poincaré bounds the variance by $1/2$, and monotone dense grids pass the bound to the continuum, since $H$ is finite. Thus $-\log q_{\Delta_L}(Y)/L^2\to\rho_{\rm typ}/2$ in probability. Adding either deterministic threshold $\pm O(1/L)$ to $Y$ has no effect on this limit, by the same shift inequality and the bounded norm tilt in the comparison proof §1.

To see strictness, take the square $[0,L]^2$ and let $A$ denote $X\ge Y$ there. Then $\Pr(A)=\exp(-(\rho+o(1))L^2)$. Put $D=(X-Y)/\sqrt2$ and $S=(X+Y)/\sqrt2$. Take $m\asymp L^2$ grid points of sufficiently large fixed spacing. Their $D$ covariance has spectrum in $[.9,1.1]$. On $A$ the sampled $D$ entries are nonnegative. The probability of this and of their sum being below $\epsilon m$ is at most $(C\epsilon)^m$ by the joint density bound and the simplex volume $(\epsilon m)^m/m!$. Choose $\epsilon$ so small this is at most $e^{-L^2}\Pr(A)$. The independent field $S$ has sampled sum of variance at most $1.1m$. Consequently
$$
\Pr\left(A,\ \sum Y\ge-\epsilon m/(2\sqrt2)\right)\le e^{-cL^2}\Pr(A)
$$
for a constant $c>0$. The displayed constraint on $Y$ alone has probability tending to one. Jensen conditional on that constraint yields $H([0,L]^2)\ge(\rho+c-o(1))L^2$, proving strictness.

## Interior comparison

Set $L=\log n$ and $R=L^{100}$ as before. Use the proof of (6) in the comparison draft separately for each permutation. It couples each of the four signed **centered** counts of a single permutation, normalized by $\sqrt\lambda$, to independent copies of the field with error at most $1/L$ except with probability $O(e^{-cL^3})$. Reverse signs at both off-diagonal corners for both permutations. Conditional on the entire coupling for $\sigma$, the coupling for $\pi$ is independent. With probability tending to one over the first coupling, the interior probability given $\sigma$ is squeezed between the two corresponding products of four Gaussian random-barrier probabilities, up to additive $O(e^{-cL^3})$. Use threshold $2/L$ on $\Delta_{L-3\log R}$ for the lower bound, and $-4/L$ on the triangle one unit smaller for the upper bound by rounding as before, allowing the oscillation of both fields. The Gaussian result shows that the normalized negative logarithm tends in probability to $2\rho_{\rm typ}$ and the exceptions are negligible.

## Boundary with one permutation fixed

Use geometric tiles as in §3 of the comparison draft, choosing a fixed ratio less than $1.05$. Write $I,J$ for maximal sides, $\lambda=IJ/n$ and $m=\min(I,J)$. Write $X_{ij},Y_{ij}$ for the two unsigned counts. Throughout a tile $\alpha_{ij}=ij/(IJ)\ge 1/2$. By the same two-parameter martingale and Doob inequalities applied to one centered permutation count,
$$
\mathbb E\max_{\rm tile}|Y_{ij}-ij/n|^2\le C\lambda.
$$
Also, given $X_{IJ}=k$,
$$
\mathbb E\left[\max_{\rm tile}|X_{ij}-\alpha_{ij}k|^2\mid X_{IJ}=k\right]\le Ck.
$$
Indeed the $k$ points are uniformly placed nonattacking rooks, given by independent random row and column orders with $k$ common labels matched. Revealing rows and columns from their far ends, $X_{ij}/\alpha_{ij}$ is a reverse martingale in the side lengths with commuting filtrations. At the smallest sides its variance is $O(k)$ since indicators of different common labels surviving have nonpositive covariance, by sampling without replacement. Apply Doob twice to the centered martingale.

Put $D=\log L$. Simultaneously on all $O(L^2)$ tiles, with probability tending to one,
$$
\max_{\rm tile}|Y_{ij}-ij/n|\le C(D\sqrt\lambda+D^2).
$$
For this stronger tail apply the same forward martingale argument with Doob's $L^p$ bound twice, $p=\lceil D\rceil$, to $(Y_{ij}-ij/n)/((n-i)(n-j))$. The terminal centered hypergeometric $L^p$ norm is $O(\sqrt{p\lambda}+p)$ by the exponential bound of the comparison proof. Take a sufficiently large multiple of this norm for the union bound.

For $\lambda\ge D^6$, to meet all inequalities in a tile take $k$ at signed distance between $C' D\sqrt\lambda$ and $(C'D+1)\sqrt\lambda$ from $\lambda$ in the favorable direction. This has probability at least $e^{-O(D^2)}$. Indeed the hypergeometric mass ratio at $k+1$ versus $k$ is $(I-k)(J-k)/((k+1)(n-I-J+k+1))$, whose log is $O((|k-\lambda|+1)/\lambda)$ in this range and back to the central window. Here $I,J\le n/2$, so all four factors at the mean are at least $\lambda$ before the unit corrections. Compare to the $O(\sqrt\lambda)$ central window carrying constant probability by Chebyshev. Given such a $k$, the second moment bound for $X$ gives success probability at least half for $C'$ large. Only $O(L\log L)$ of these tiles meet the discarded boundary.

For $\lambda<D^6$, requiring $X\le Y$ costs $O(\lambda)$ in negative log probability by demanding $X_{IJ}=0$. Indeed the smaller side is $o(n)$ and the larger at most $n/2$, so the product for avoiding all hits gives this bound. For $X\ge Y$ no restriction is needed if $Y_{IJ}=0$. If $Y_{IJ}=k>0$ and $k$ is at most the smaller of the two minimal sides, require at least $k$ hits in the smallest rectangle. This costs
$$
O\big(\lambda+k\log_+(Ck/\lambda)\big).
$$
For sides $u,v$ of that rectangle, the probability of exactly $k$ is at least
$\binom uk(v)_{\underline k} n^{-k} e^{-O(\lambda)}$
by choosing the hitting rows and avoiding further hits. Use $\binom uk\ge(u/k)^k$ and $(v)_{\underline k}\ge(v/e)^k$. By the simultaneous bound applied also at $(I,J)$ we have $k\le C D^6$. With high probability every tile with $\lambda<L^{-4}$ has zero hits by a union bound, so the cost is at most $O(D^7)$ for each relevant tile. Only $O(L\log L)$ tiles have $L^{-4}\le\lambda<D^6$, and the summed means below $L^{-4}$ are negligible.

Finally if $k$ exceeds the smaller minimal side then $m=O(D^6)$ and, writing $M=\max(I,J)$, we have $k\ge m/2$. With high probability no such tile has $M<n/L^6$, by Markov's inequality and a union bound since $2\lambda/m=2M/n$. On the remaining tiles the larger minimum side exceeds $m$, so require that all $m$ positions on the short side hit that longer minimum side. This maximizes the count everywhere on the tile, costing $O(m\log L)$. All boundary log costs thus sum to $o(L^2)$ with probability tending to one. The rank-variable Harris argument applies to $\pi$ alone for every fixed $\sigma$, so multiplying the interior and boundary probabilities proves the theorem.
