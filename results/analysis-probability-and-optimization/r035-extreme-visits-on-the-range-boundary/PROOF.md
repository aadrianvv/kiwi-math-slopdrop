# Poisson extremes on the inner boundary of a planar random walk

Let $S$ be simple symmetric random walk starting at 0 in $\mathbb Z^2$. Write $R_n=\{S_0,\dots,S_n\}$, $K_n(x)=\sum_{j=0}^n\mathbf1_{\{S_j=x\}}$, and $T_D=\inf\{j\ge1:S_j\in D\}$. Fix a finite nonempty $H\subset\mathbb Z^2\setminus\{0\}$ with 0 in the infinite component of its complement. Put
$$
 \partial_H R_n=\{x\in R_n:(x+H)\cap R_n=\varnothing\},\qquad
 X_n(k)=\#\{x\in\partial_H R_n: K_n(x)\ge k\}.
$$
Write $M_H(n)$ for the maximum of $K_n$ on this boundary, setting the empty maximum to zero. Set
$$
 G=H\cup\{0\},\qquad p=\Pr(T_{\{0\}}<T_H),\qquad
 \beta=1/\log(1/p).
$$
Here $0<p<1$ by the escape path and a simple path to $H$.

**Theorem.** For every fixed $0<\delta<1$, almost surely
$$
 \frac{M_H(n)}{\log n}\longrightarrow\beta,\qquad
 \frac{\log X_n(\lceil\delta\beta\log n\rceil)}{\log n}\longrightarrow 1-\delta .
$$
This answers [Okada (2016), Open problem 1](https://arxiv.org/abs/1606.03787) for nonempty $H$. See the [literature notes](PRIOR.md). The assumption on $H$ allows bounded holes away from the origin. As usual the question concerns nonempty forbidden sets, since for the empty set $p=1$ in the plane and the proposed constant is undefined. We also obtain a second-order result. Define the positive constants
$$
 C=\lim_{n\to\infty}(\log n)\Pr(T_G>n),\qquad
 D=\lim_{n\to\infty}(\log n)\Pr(T_H>n).
$$
For any integers $k=k_n$ with $k=\beta(\log n-2\log\log n)+O(1)$,
$$
 d_{\rm TV}\big(\mathcal L(X_n(k)),\operatorname{Pois}(\Lambda_n)\big)\to0,
 \qquad
 \Lambda_n= CD\exp\!\left(-\frac{\beta C^2}{\pi p}\right)
                 \frac{n p^{k-1}}{(\log n)^2}.                     \tag{1}
$$
In particular $\Pr(M_H(n)<k)=\exp(-\Lambda_n)+o(1)$, retaining the lattice oscillation. The same Poisson result holds for the ordinary inner boundary (at least one of the four neighbors unvisited), taking $p=1/2$, $C=\pi/2$, $D=\pi$ and multiplying $\Lambda_n$ by four.

Section 6 gives the joint limit of times, visit counts and locations with the walk. Section 7 treats transient simple walks. See [the source notes](PRIOR.md) for the scope of the comparison with previous work.

## 1. Finite forbidden sets

We record the constants and estimates needed below. Use the [classical planar potential kernel](https://www.math.uchicago.edu/~lawler/srwbook.pdf) (Lawler and Limic, Proposition 4.4.2 and Theorem 4.4.4) $a(x)$, normalized by $a(0)=0$, $(P-I)a=\mathbf1_{\{0\}}$ and $a(x)=(2/\pi)\log|x|+c+o(1)$ at infinity, where $P$ is the simple walk transition operator. In particular $a(e)=1$ at every neighbor. Let $F$ be any finite nonempty set. For the positive hitting time from 0, optional stopping at $T_F\wedge n$ gives for $b\in F$
$$
 \lim_n\mathbb E[a(S_n-b);T_F>n]
     = a(-b)+\mathbf1_{\{b=0\}}-\mathbb E a(S_{T_F}-b).
$$
Here recurrence ensures a hit almost surely. On $\sqrt n/\log^2 n\le |S_n|\le \sqrt n\log^2 n$ the kernel is $(\log n)/\pi+O(\log\log n)$. The omitted event has probability $O(\log^{-4}n)$ by the local central limit bound and the second moment, and the kernel is $O(\log n)$ everywhere reachable. Thus $(\log n)\Pr(T_F>n)$ tends to $\pi$ times the displayed right side. This limit is strictly positive whenever a positive-time path from 0 can avoid $F$ and reach the infinite component. Indeed, follow a fixed such path to a distant point $x$ with $a(x-b)>\max_{z\in F}a(z-b)$ and apply the same estimate from $x$. This gives the asserted $C,D$. For $G$ take a simple escaping path from 0.

Write $\nu_x$ for the hitting distribution on $G$ from $x\notin G$. It converges as $|x|\to\infty$ to a probability vector $\nu$. Indeed, optional stopping for the bounded harmonic differences $a(\cdot-b)-a(\cdot-b')$ shows that every limit has $\sum_{z\in G}\nu(z)a(z-b)$ constant over $b\in G$. Such a vector is unique. For the difference $w$ of two solutions, $\sum w=0$ and $\sum_z w(z)a(x-z)$ tends to zero at infinity and is constant on $G$. By recurrence and bounded optional stopping the function is constant everywhere, hence zero. Applying $P-I$ gives $w=0$. Averaging the formula for $C/\pi$ over $b$ with weights $\nu(b)$ cancels the two potential terms, so $\nu(0)=C/\pi$. Therefore
$$
 p_n:=\Pr(T_{\{0\}}<T_H,\ T_{\{0\}}\le n)
       =p-\frac{C^2+o(1)}{\pi\log n}.                              \tag{2}
$$
Indeed $p-p_n=\mathbb E[\nu_{S_n}(0);T_G>n]$ and bounded regions at time $n$ have probability $O(1/n)$. For $H=\{e\}$ the formula for $C$ at $b=0,e$ gives $C/\pi=p=1-p$, and $D=\pi$.

## 2. First moments and independent time blocks

Denote $\Pr(T_G>j),\Pr(T_H>j)$ by $c_j,d_j$. Count an exceedance at its first visit $i$. Reversing the path before $i$ requires avoidance of $G$ up to $i$. After $i$ there must be $k-1$ successive first returns avoiding $H$, followed by avoidance of $H$ alone for the remaining time. Write $f(j)=\Pr(T_{\{0\}}=j<T_H)$. The Markov property gives exactly
$$
             \mathbb E X_n(k)=\sum_{s\le n} f^{*(k-1)}(s)
                                 \sum_{i=0}^{n-s}c_i d_{n-s-i}.    \tag{3}
$$
For $k=1$ the convolution power is unit mass at zero. The inner convolution at argument $t$ is asymptotic to $CDt/\log^2 t$ as $t\to\infty$, by removing $t/\log^3 t$ terms at each end. Its maximum for $0\le t\le n$ is therefore at most $(CD+o(1))n/\log^2 n$. This gives an upper bound with factor $p_n^{k-1}$. A matching lower bound follows by restricting each return to length at most $n/\log^3 n$, since then $s=o(n)$ for $k=O(\log n)$, and (2) gives $p_{\lfloor n/\log^3 n\rfloor}^{k-1}\sim p_n^{k-1}$. Hence
$$
            \mathbb E X_n(k)\sim CD\,\frac{n p_n^{k-1}}{\log^2 n}
                    \quad(1\le k=O(\log n)).                       \tag{4}
$$
At the extreme threshold this is asymptotic to (1).

Divide the $n+1$ observation indices into $\lceil(\log n)^{12}\rceil$ consecutive blocks as equal as possible, of sizes $m\asymp n/\log^{12} n$. Count independently within each block, translating to its starting point. The sum of the expected block counts is asymptotic to the same quantity (4) by (2). Moreover the expected number of indices counted both globally and in their own block is also asymptotic to (4). Indeed for each index at distance at least $n/\log^{13}n$ from the right end of its block, impose full past avoidance of $G$ relative to the index, then $k-1$ safe returns each of length at most $n/\log^{16}n$, then avoidance of $H$ to time $n$. This suffices for both counts and has probability at least $c_n p_{\lfloor n/\log^{16}n\rfloor}^{k-1}d_n$. There are $(1-o(1))n$ eligible indices. Thus the expected number of mismatches is $o(1)$ at the extreme threshold. The argument applies separately to any fixed number of forbidden sets.

## 3. Pairs in one block

We use either the given $H$ alone or the four singleton-neighbor sets simultaneously. In the latter case count pairs (site, missing direction) for now. Consider two tests centered at distinct sites $x,y$ with forbidden sets $x+H_1,y+H_2$. They have the same individual return probability $p$. Omit impossible pairs where one center is forbidden. Kill on the union of the two forbidden sets and let
$$
 Q=\begin{pmatrix}a&b\\b&c\end{pmatrix}
$$
give probabilities of the next positive-time visit to $\{x,y\}$ before killing, starting at each center. Symmetry follows by reversal of each contributing finite path. Its spectral radius $\lambda$ is less than one since from each center there is a positive probability to reach the killing set within a fixed finite number of steps. Starting from either center the probability of at least $2k$ total visits before killing, including the initial visit, is at most $\sqrt2\lambda^{2k-1}$ by the matrix norm.

Two estimates hold uniformly over displacements.
$$
           \lambda\le\lambda_*<\sqrt p,\qquad
           \lambda\le p+O(1/\log |x-y|)\quad (|x-y|\to\infty).      \tag{5}
$$
For the second, $a,c\le p$, and reaching the other center without hitting a chosen forbidden point near the start costs $O(1/\log|x-y|)$ by optional stopping of the potential kernel about that point at hitting it or exiting a ball of radius $|x-y|/2$.

For strictness at each displacement take $a\ge c$ by symmetry. Then
$$
 p\ge a+b^2/(1-c)
   =a+(\lambda-a)(\lambda-c)/(1-c)
   \ge a+(\lambda-a)^2/(1-a)
   =\lambda^2+\frac{a(1-\lambda)^2}{1-a}.
$$
The first bound counts a direct return or one through the other site, with both restrictions in force. If $a=0$ then $c=0$ too. In that case $b\le1/4$ because any path from $x$ to $y$ before killing of length greater than one must start at a nonforbidden neighbor different from $y$, allowing a direct two-step return. But $p>1/16$, since an infinite simple path avoiding the single forbidden set supplies safe first returns of both lengths two and four. This proves strictness, and the large-distance estimate makes it uniform.

Consider ordered pairs of distinct exceedances in a block, with the earlier first visit at time $i$. Given its location $x$, sum over displacements to the later center. With fixed small $\epsilon>0$, displacements up to $n^\epsilon$ give, after summing over all blocks and anchor times,
$$
                  O(n^{1+2\epsilon}\lambda_*^{2k-1})=o(1)
$$
by (5) for sufficiently small $\epsilon$. For distances above $n^\epsilon$ the probability bound for each displacement is $O(p^{2k})$, since $k=O(\log n)$. The displacement range may be truncated at $\sqrt m\log n$ per block, with negligible contribution even to expected pairs by the maximal exponential bound for simple walk and the deterministic $O(n^2)$ cap. Thus the remaining sum is
$$
                      O(nm\log^2 n\,p^{2k})=o(1)
$$
by the choice of block size. The use of a deterministic anchor time here is legitimate. Drop all past restrictions and use the fresh future from $S_i$, as both sites still require all their visits from this time onward. For two distinct missing directions at the same center, safe returns avoiding both have probability $p'<p$ by the extra forbidden two-step excursion. Their contribution is $O(n(p')^{k-1})=o(1)$.

Hence the sum of the second factorial moments of the independent block counts is $o(1)$. Replacing each by its nonempty indicator loses $o(1)$ in mean. Those independent indicators have maximum success probability $o(1)$ by (4) and total mean asymptotic to the required bounded parameter. The elementary Poisson approximation for independent Bernoulli variables proves (1), using the mismatch estimate of §2. In the four-direction case the same-site estimate also applies globally, so counting sites only once changes the answer with probability $o(1)$. This proves the claimed ordinary-boundary result.

## 4. Almost sure abundance of available centers

We first show
$$
            |\partial_H R_n|\sim CD\,n/\log^2 n\quad\text{a.s.}      \tag{6}
$$
The corresponding expectation is (4) with $k=1$. For singleton $H$ the almost sure assertion follows from [Deligiannidis, Gouëzel and Kosloff, Theorem 12](https://arxiv.org/abs/1810.10454), reversing the offset to fit their convention. Their aperiodicity permits simple random walk. The theorem gives the same constant in mean and almost surely.

For a finite set of sites $R$ any count of the form $|\partial_A R|$ or $|\partial_A R\cup\partial_B R|$ is subadditive under union, since absence from a union implies absence from both pieces. Each has an asymptotic expectation on scale $n/\log^2 n$ by (4) and inclusion-exclusion, for nonempty $A,B\subset H$. Its almost sure upper limit on that scale is at most the corresponding constant. Indeed bound it above by the sum of the counts in the independent blocks of §2. Each block count lies in $[0,m]$, and the total mean has the same asymptotic. For each fixed $\eta>0$ the chance that this sum exceeds its mean by $\eta n/\log^2 n$ is at most $\exp(-c_\eta\log^8 n)$ by Hoeffding, summable over $n$. The reverse inequality for $\partial_{A\cup B}$ follows inductively from the identity
$$
 |\partial_{A\cup B}R|=|\partial_A R|+|\partial_B R|-|\partial_A R\cup\partial_B R|
$$
by taking lower limits, starting with singletons. This proves (6).

## 5. Erasing and reinserting safe loops

Fix an integer $l$ large enough that $p_l>0$. Color the lattice by residue classes modulo a fixed integer exceeding $2l+2\max_{h\in H}|h|+2$ in both coordinates. Work with one color at a time on the infinite walk. At the first visit to each site of this color erase the initial string of successive first-return excursions of length at most $l$ avoiding the site's translate of $H$, stopping before the first failed trial. Keep the initial visit. All erased excursions stay within distance $l$ of the site, and no such excursion contains any other site of this color or meets its translated forbidden set.

Conditional on the entire retained path, the erased counts attached to the successive newly visited centers of the given color are independent with law $\Pr(J\ge t)=p_l^t$ for integers $t\ge0$. Indeed at the first new center run independent trials until failure. A trial ends at the earliest of a return, a hit of the forbidden set or $l$ steps, giving success to a safe return at step $l$ as well. The successful trial count is geometric, independent of the failed trial path. Keep the latter, then continue independently. No other center can be met during a trial, and which centers have already been visited is unchanged by deleting successes. This sequential construction of the walk can equivalently sample all counts independently after the retained walk, establishing the conditional statement.

For each prefix of $m$ retained steps, take the centers of the color in its $H$-boundary, excluding its final site. If there are $s$ such centers, the number with $J\ge k-1$ is conditionally binomial with parameters $s,p_l^{k-1}$. Fix $0<\delta<1$ and $k=\lceil\delta\beta\log n\rceil$. For the given $n$ apply this observation simultaneously to all $0\le m\le n$. For any fixed $c>0$, except with a summable probability, every prefix having $s\ge cn/\log^2 n$ has at least $\tfrac12s p_l^{k-1}$ such successes, provided $\delta\beta\log(1/p_l)<1$. Indeed the binomial lower-tail bound is exponential in $n^{1-\delta\beta\log(1/p_l)}/\log^2 n$ or stronger. Take a union bound also over the finitely many colors. This uniformity permits a random prefix length.

At actual time $n$ the retained portion so far ends at some such prefix, possibly in the sense that the original walk is partway through deleted excursions at its final site. The visited centers and their boundary status are identical in the two prefixes, since no erased excursion touches the relevant forbidden sets. Every counted success except the excluded final site has completed all its erased excursions. By (6), some color supplies $\gg n/\log^2 n$ candidates eventually almost surely. Therefore the lower logarithmic exponent of $X_n(k)$ is at least $1-\delta\beta\log(1/p_l)$. Let $l\to\infty$ to get $1-\delta$.

For the upper bound, throughout $2^j\le n<2^{j+1}$ count every first visit before $2^{j+1}$ followed by at least $\lceil\delta\beta\log(2^j)\rceil-1$ safe returns at any future times. The expected count is $O(2^{j(1-\delta)})$. Markov and Borel–Cantelli give the upper logarithmic exponent $1-\delta$ for $\delta<1$, and exclude any such site eventually if $\delta>1$. Intersect over rational $\delta$ and use monotonicity in the threshold. This proves the two almost sure assertions.

## 6. Times and locations of extreme sites

There is a joint version of (1). In either the fixed-$H$ or ordinary case let $\Lambda_n$ denote the corresponding mean parameter, including the factor four when applicable. Along any subsequence with $\Lambda_n\to\Lambda$, take the point measure with one atom
$$
          \big(i_x/n,\ K_n(x)-k,\ x/\sqrt n\big)
$$
per qualifying site, where $i_x$ is its first visit. Jointly with the linearly interpolated path $W_n(t)=S_{nt}/\sqrt n$, this converges in law to
$$
               \left(\sum_{(t,j)\in\Pi}\delta_{(t,j,W(t))}, W\right).
$$
Here $W$ is Brownian motion of covariance $tI/2$ at time $t$ and $\Pi$ is an independent Poisson point process on $[0,1]\times\mathbb Z_{\ge0}$ with intensity
$$
                     \Lambda\,dt\,(1-p)p^j\qquad (j\ge0).
$$
Use weak convergence of finite measures and uniform convergence for paths.

First omit the space coordinate. For any fixed integer $J>0$ the expected number of atoms of excess at least $J$ tends to $\Lambda p^J$ by (4) and the same-site estimate. For smaller excesses use the block coupling at levels $k,\dots,k+J$, locating each atom at the left endpoint of its block up to a vanishing time error. The coupling matches all these threshold indicators with probability tending to one. Let $B=\lceil(\log n)^{12}\rceil$. Retain only blocks with exactly one qualifying atom at level $k$ and record it if its excess is below $J$. By §3 this deletion has expected cost $o(1)$ apart from the excess cutoff. For each $0\le j<J$, (4) at levels $k+j$ and $k+j+1$ gives expected number of atoms with excess $j$ in each block
$$
                \frac{\Lambda(1-p)p^j+o(1)}{B}
$$
uniformly before deletion, counting directions when applicable. The sum of the errors from deletion over blocks is $o(1)$. Independence now gives the Poisson limit. Indeed for any nonnegative continuous test function $g$ on the truncated space the block Laplace factors are one minus the sum of mark probabilities times $1-e^{-g(t,j)}$ at the block endpoints. Taking logarithms gives a Riemann sum with total quadratic error $O(1/B)$.

For independence from the diffusive path, assign each block also its outgoing step to the next block when one exists. The resulting increment lists are independent. In any fixed joint characteristic function of finitely many path values, replace the times by preceding block endpoints, with vanishing error by Donsker tightness. The characteristic function integrand becomes a product of complex phases $U_b$ from the scaled block increments, of modulus one. Write $V_b$ for the truncated Laplace factor as a random variable in that block. Then $0\le V_b\le1$ and $\Pr(V_b\ne1)=O(1/B)$. Outside an event of probability at most $O(e^{-c\log^2 n})$ per block, $|U_b-1|\le C\log n/\sqrt B$ by the bounded-increment exponential inequality. Consequently
$$
       \sum_b|\mathbb E(U_bV_b)-\mathbb E U_b\,\mathbb E V_b|=o(1)
$$
by subtracting one from each variable in the covariance. Products thus factorize up to $o(1)$. Donsker's theorem, tightness of the truncated measures by bounded expected mass, and the excess tail bound as $J\to\infty$ give the joint limit and independence. Finally evaluation of a continuous path at the atom times is continuous for these topologies, as is seen by truncating the excesses and using uniform convergence on $[0,1]$. This restores the space coordinates.

## 7. Transient counterpart

For simple walk on $\mathbb Z^d$, $d\ge3$, retain the same condition on the finite nonempty $H$, and define $p,\beta,G$ as above. Put
$$
          C=\Pr(T_G=\infty),\qquad D=\Pr(T_H=\infty).
$$
Both are positive by following a simple path to a distant point and using decay of the transient Green function. For $k=\beta\log n+O(1)$ the Poisson conclusion (1) and the marked limit in §6 hold with
$$
                 \Lambda_n= CD\,n p^{k-1},
$$
using Brownian covariance $tI/d$. For the ordinary boundary use the constants for one singleton neighbor and multiply this parameter by $2d$.

Indeed, the local central limit bound gives $0\le p-p_r\le\sum_{t>r}\Pr(S_t=0)=O(r^{1-d/2})$. The convolution in (3) at $t$ is now asymptotic to $CDt$, so (4) becomes $\mathbb E X_n(k)\sim CD n p^{k-1}$ by restricting returns to length at most $\sqrt n$ for the lower bound. The uniform strict inequality in (5) holds by the same argument, with $1/(2d)$ replacing $1/4$ and $p>1/(2d)^2$. At large distances $b=o(1)$ by decay of the unrestricted Green function.

Use $B=\lceil n^{1-u}\rceil$ blocks of sizes $m\asymp n^u$ for fixed sufficiently small $u>0$. In the overlap argument discard the final $\lceil m^{2/3}\rceil$ indices of each block and restrict all required returns to lengths at most $\lfloor\sqrt m\rfloor$. Their summed length fits, and $p_{\lfloor\sqrt m\rfloor}^{k-1}\sim p^{k-1}$, giving the same mismatch estimate. A displacement within one block has length at most $m$, so all pairs of distinct centers cost at most
$$
                  O(n m^d \lambda_*^{2k-1})=o(1)
$$
by taking $u$ small enough, using $\lambda_*^2<p$. The same-site bound, Poisson approximation and joint convergence argument are unchanged.

## Reviewed companion from the December campaign

Incumbent R035 already fixed general H OP1 plus stronger Poisson second-order theorem. Retained new elementary proof as alternate and moving subpower OP2 partial extension only; no separate rank. See [okada-planar-translated-boundary-favorite-sites](supporting/okada-planar-translated-boundary-favorite-sites.md); [okada-moving-subpower-boundary-favorites](supporting/okada-moving-subpower-boundary-favorites.md).
