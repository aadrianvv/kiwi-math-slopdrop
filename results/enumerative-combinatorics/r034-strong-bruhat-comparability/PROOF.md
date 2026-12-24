# The Brownian sheet constant in strong Bruhat comparability

For independent uniform permutations $\pi,\sigma\in S_n$, let $\pi\le_B\sigma$ denote strong Bruhat order. For a standard Brownian sheet $B$ put
$$
 \psi=\lim_{T\to\infty}
    \frac{-\log\Pr\{B(s,t)\ge-1,\ 0\le s,t\le T\}}{(\log T)^2}.
$$

**Theorem.** With natural logarithms,
$$
 -\log\Pr(\pi\le_B\sigma)=\psi(\log n)^2+O(\log n\log\log n).           \tag{1}
$$
This gives the same precision for comparability in either direction. The difference between the two logarithms is at most $\log 2$.

[Hammett and Pittel (2006)](https://arxiv.org/abs/math/0605490) initiated the probability problem. [Christo and Michelen (February 2026), Theorem 1 and (5)–(7)](https://arxiv.org/abs/2602.16625) proved the scale $\exp(-\Theta(\log^2 n))$, refuting the original prediction of polynomial decay, and conjectured the leading constant in (1). We prove that conjecture with a remainder. We reproduce the identification of the Brownian-sheet exponent to make all factors in the comparison explicit.

There are four corners, each giving a triangle in logarithmic coordinates. We couple their counts simultaneously to four independent Gaussian fields except on events much less likely than comparability. To keep the discarded regions inexpensive we use positive association and an elementary maximal inequality. For the Gaussian comparison we require a boundary error in the persistence probability of a triangle.

## 1. Gaussian persistence on triangles

Let $G$ be the continuous stationary Gaussian field on $\mathbb R^2$ of covariance
$$
          R(p,p')=\exp(-\|p-p'\|_1/2).
$$
It is realized by $e^{-(u+v)/2}B(e^u,e^v)$ at $p=(u,v)$. Write $F(E)=-\log\Pr(G\ge0\text{ on }E)$. For the square $Q_L=[0,L]^2$ and triangle $\Delta_L=\{u,v\ge0:u+v\le L\}$ there is a constant $\rho>0$ such that
$$
 \lim_{L\to\infty}F(Q_L)/L^2=\rho,\qquad
 F(\Delta_L)=\rho L^2/2+O(L\log L).                                  \tag{2}
$$

Indeed $F$ is subadditive under union by Gaussian positive association. The unit square has finite cost by regressing on a corner, which has covariance bounded below everywhere on the square, and using continuity of the residual. Tiling a large square with squares of any fixed side, allowing overhang, gives the limit equal to the infimum of $F(Q_L)/L^2$. Positivity follows by sampling on a grid of sufficiently large fixed spacing. Every row sum of the off-diagonal correlations is then at most $1/10$, so for $m$ samples their joint density is bounded by $(11/9)^{m/2}$ times that of independent centered normals of variance $11/10$. This gives an exponentially small orthant probability. Splitting a square into two triangles gives $F(\Delta_L)\ge\rho L^2/2$.

For the other direction we record a decoupling estimate. Take finitely many compact pieces mutually at $\ell^1$ distance at least $d$ for $d$ large. Then
$$
               F\left(\bigcup E_i\right)
                    \ge (1-C e^{-d/4})\sum_i F(E_i).                  \tag{3}
$$
On any finite grids inside the pieces, let $A$ be the covariance of independent copies across the pieces, and $D$ the global covariance $\exp(-\|p-p'\|_1/4)$. The covariance $(1-\epsilon)A+\epsilon D$ with $\epsilon=e^{-d/4}$ dominates $R$ entrywise, with equal variances. It therefore suffices by Slepian to bound its orthant probability above.

Write $P(x)=\Pr(X\le x)$ for $X\sim N(0,A)$ with coordinatewise inequalities. The covariance is invertible at distinct points by the positive spectral density of $R$. By Prékopa's theorem $P$ is log concave, so $P(x)\le P(0)e^{\nu\cdot x}$ with $\nu=\nabla\log P(0)\ge0$. Differentiating the translated density shows that $-A\nu$ is the conditional mean of $X$ on this negative orthant. Jensen's inequality on that event gives
$$
    e^{\nu^\top A\nu/2}=\mathbf E e^{-\nu\cdot X}
       \ge P(0)e^{\nu^\top A\nu},\qquad \nu^\top A\nu\le2\log(1/P(0)).
$$
Group sites in half-open unit squares indexed by $j\in\mathbb Z^2$, with $w_j$ the sum of weights $\nu$ in each. Each such square meets at most one piece. Thus
$$
 \nu^\top A\nu\ge e^{-1}\sum_j w_j^2,\qquad
 \nu^\top D\nu\le C\sum_{j,k} e^{-\|j-k\|_1/4}w_jw_k\le C'\sum_j w_j^2 .
$$
For an independent Gaussian $Z$ of covariance $D$ the mixed orthant probability is at most
$$
 \mathbf E P\big(\sqrt{\epsilon/(1-\epsilon)}\,Z\big)
           \le P(0)\exp\left(\frac{\epsilon}{2(1-\epsilon)}\nu^\top D\nu\right)
           \le P(0)^{1-C\epsilon}.
$$
Increasing to dense grids proves (3).

Now tile a square of side $m(L+4d)$ with $m^2$ squares of side $L+4d$. Place one triangle of side $L$ at distance $d$ from the bottom and left edges of each tile, and a reflected copy at distance $d$ from the top and right edges. These triangles have mutual distances at least $d$. By (3), division by $m^2$ and passage to the limit give
$$
     2(1-C e^{-d/4}) F(\Delta_L)\le \rho(L+4d)^2 .
$$
Take $d=8\log L$ to prove (2).

The estimate for $\Delta_L$ remains true with either constant threshold $\pm O(1/L)$. Indeed take $Y$ equal to the sum of $G$ over integer sites of $[0,\lceil L\rceil]^2$. Then $\operatorname{Var}Y=O(L^2)$ and $\mathbf E[G(p)Y]\ge c>0$ throughout. Exponential tilting by $\exp(\pm\lambda Y-\lambda^2\operatorname{Var}Y/2)$ for suitable $\lambda=C/L$ shifts the means by at least the required amount in either direction. For the zero-threshold event of probability $P$ the log probability under either tilt differs from $\log P$ by $O(L)$. For the upper bound use Hölder with exponent $L$ on the likelihood. For the lower bound use conditional Jensen and $|\mathbf E[Y\mid\text{event}]|\le\sqrt{2\operatorname{Var}(Y)\log(1/P)}$, by the Gaussian exponential moment bound. Monotonicity then gives the assertion.

Finally put $T=e^L$. In log coordinates Brownian-sheet survival requires
$$
        G(u,v)\ge-e^{-(u+v)/2}\qquad (u,v\le L).
$$
On $u+v\ge 2\log L$ this implies the threshold $-1/L$ on a reflected triangle of side $2L-2\log L$. Conversely impose threshold zero on $u+v\ge0$ within the domain, a triangle of side $2L$, and pay only $O(L)$ extra cost for the rest. Indeed cover the strip $-j-1\le u+v\le-j$ by $O(L+j+1)$ unit squares for each integer $j\ge0$, requiring threshold $-e^{j/2}$ throughout each square. By the Gaussian supremum tail bound their individual costs are $O(\exp(-c e^j))$, enlarging constants for bounded $j$. Add costs by positive association and take countable limits. This proves
$$
                               \psi=2\rho.                             \tag{4}
$$

## 2. Interior corner counts

By the rank criterion the event in (1) requires the permutation matrix of $\pi$ to have at least as many points as that of $\sigma$ in every top-left rectangle. Equivalently, test each corner with integer sides $1\le i,j\le n/2$, requiring nonnegative differences at top left and bottom right and nonpositive differences at the other two corners. This follows by complementing rows or columns and using the deterministic margins. Let $Z(i,j)$ at any one corner be the signed count difference, with sign chosen to require $Z\ge0$. Put
$$
   L=\log n,\quad R=L^{100},\quad p=i/n,\quad q=j/n,\quad \lambda=npq .
$$
Call a test interior if
$$
                p,q\le R^{-1},\qquad \lambda\ge R.                  \tag{5}
$$
Under $u=-\log(Rp),\ v=-\log(Rq)$ this is precisely the integer-point grid in $\Delta_D$ with $D=L-3\log R$, using the transformed coordinates.

**Coupling.** There are four independent copies of $G$, one per corner, coupled with the two permutations so that except with probability at most $\exp(-c L^3)$,
$$
       \left|\frac{Z(i,j)}{\sqrt{2\lambda}}-G(u,v)\right|\le 1/L
                                                                        \tag{6}
$$
for all tests (5) at all four corners. Also, throughout $\Delta_D$, each field has oscillation at most $1/L$ between points at sup distance at most $3L^{-12}$, outside a further exception of the same size.

We give details of the accuracy because a polynomial error in probability would exceed the answer. Throughout, union bounds over $O(n^2)$ events of probability $C e^{-c L^3}$ are harmless. We use the standard Bernstein bounds for binomial and Poisson variables of mean $m$, giving errors at most $C(L^2\sqrt m+L^4)$ with exception $C e^{-c L^4}$.

Represent each permutation by the coordinate ranks of the first $n$ independent uniform points of an infinite sequence in $[0,1]^2$. Use independent sequences. In each corner take distances from the corresponding two edges as coordinates. Replace the ranks $i,j$ by the actual cutoffs $p,q$. Indeed with the indicated high probability the $i$th order statistic is within $C L^2\sqrt i/n$ of $p$ and similarly for $j$, by binomial concentration at the two deterministic bracketing cutoffs. Here $i,j\ge R^2$. The discrepancy in counts is bounded by the number in the deterministic difference of the outer and inner rectangles, of mean
$$
               O\big(L^2\sqrt\lambda(\sqrt p+\sqrt q)\big).
$$
Consequently the error is at most $C(L^2\sqrt{\lambda/R}+L^4)$, by the same concentration bound and $2ab\le a^2+b^2$.

Now use instead the first $N$ points where $N$ is an independent Poisson variable of mean $n$, different for each permutation. With high probability $|N-n|\le C L^2\sqrt n$. The deterministic rectangle counts change by at most their counts among the extra or omitted points, of conditional mean at most $C L^2\sqrt\lambda\sqrt{pq}$ given $N$ in this range. This costs at most the preceding error again. The new points form a homogeneous Poisson process of intensity $n$. Crucially, the four corner squares of side $R^{-1}$ are disjoint, hence their restrictions independent.

Within each such square take a grid of cutoffs
$$
          p_m=R^{-1}e^{-m h},\qquad
          h=L^{-12},\quad 0\le m\le\lceil L/h\rceil,
$$
including zero as one more cutoff. Use this same grid in the second coordinate. There are $O(L^{26})$ disjoint elementary cells. Couple their independent Poisson counts to independent normals of the respective means and variances, with absolute error $O(L^3)$ per cell except with probability $O(e^{-cL^3})$ per cell. For this step the classical one-dimensional Komlós–Major–Tusnády theorem for sums of independent copies of $\operatorname{Pois}(1)-1$ suffices. For the integer part of any mean $m\le n$, its error at that time is at most $C\log(n+1)+s$ except with probability $C e^{-cs}$, by that theorem. Take $s=L^3$, and couple the fractional Poisson and normal remainders independently with the same tail bound. These couplings may be made conditional on the realized counts.

The centered coupled normals are masses of a Gaussian white noise of intensity $n$ on the cells. Extend to the whole square by independent Gaussian noises in the orthogonal complements of the cell constants. Thus the Gaussian masses of corner rectangles, divided by $\sqrt{npq}$ at sides $p,q$, form a continuous copy of $G(u,v)$ by the intersection covariance. At the positive grid cutoffs each centered Poisson count differs from the corresponding mass by $O(L^{29})$. For every test (5), round each cutoff upwards to the nearest grid cutoff, changing it by a factor at most $e^h$. The centered count increment is bounded by $C(L^2\sqrt{\lambda h}+L^4)$ by concentration, since the added strip has mean $O(\lambda h)$. The corresponding Gaussian increment in unnormalized mass is bounded by $C L^2\sqrt{\lambda h}$ by the Gaussian tail. These bounds hold simultaneously by union bounds. All count errors combined are $o(\sqrt{\lambda}/L)$ since $\lambda\ge L^{100}$. Take signed differences of the two independent fields at each corner and divide by $\sqrt2$, proving (6).

For the modulus claim, the Gaussian increment variance is at most the $\ell^1$ distance. On square grids of meshes $h2^{-j}$ in $[0,L+1]^2$, $j\ge0$, bound every neighboring increment by $c_0 L^{-1}2^{-j/4}$. The exceptional probability is bounded by
$$
          \sum_{j\ge0} C L^{26}4^j\exp(-c c_0^2 L^{10}2^{j/2}).
$$
Continuity and chaining each point through its successive grid approximations give the claim for sufficiently small absolute $c_0$.

Let $\mathcal I$ be the event of passing all interior tests. By (6), if all four fields are at least $1/L$ throughout $\Delta_D$, then $\mathcal I$ holds off the exceptional event. Conversely, if $\mathcal I$ holds then off this exception all four fields are at least $-2/L$ on $\Delta_{D-1}$. Indeed for any point of the smaller triangle round $n p,n q$ down to integers. Their sizes before rounding are at least $R^2$, so the resulting logarithmic changes are $O(R^{-2})$, and all rounded points still satisfy (5). By (2), its threshold extension and independence we obtain
$$
                  -\log\Pr(\mathcal I)=2\rho L^2+O(L\log L).         \tag{7}
$$
The exceptional probabilities are negligible even relative to either comparison probability.

## 3. Paying for the boundary

The probability of passing all tests is at least the product of the probabilities for any covering by families of tests. Indeed choose the entries of a permutation successively by independent uniform ranks among the unused values. Increasing a single rank by one exchanges the chosen entry with a larger entry appearing later, leaving all other positions unchanged. Every top-left count can only decrease. Reverse the rank coordinates of $\pi$ and keep those of $\sigma$, so all tests are increasing in independent variables. Apply Harris's inequality. This is the elementary positive association underlying the permutation comparison.

For a fixed small absolute $\gamma>0$ group side lengths at each corner into tiles using the intervals
$$
     (1+\gamma)^j\le i<(1+\gamma)^{j+1},\qquad j=0,1,\ldots,
$$
and similarly in the other coordinate, cutting off at $\lfloor n/2\rfloor$. For a nonempty tile write $i_0,j_0$ and $I,J$ for the coordinate minima and maxima, and $\lambda_1=IJ/n$. We claim that passing the entire tile has log cost at most
$$
                         C\min(1,\lambda_1).                           \tag{8}
$$
When $\lambda_1\le1/2$ it suffices to have no points of the adverse permutation in the largest rectangle. This has probability at least $1-\lambda_1$.

Otherwise $\lambda_0=i_0j_0/n\ge1/4$ if $\gamma$ is small enough. At the lower corner $Z(i_0,j_0)$ is a symmetric difference of independent hypergeometric variables of mean $\lambda_0$, each of variance $i_0j_0(n-i_0)(n-j_0)/(n^2(n-1))\asymp\lambda_0$. The centered fourth moments are $O(\lambda_0^2)$. Indeed for each count $X$,
$$
      \mathbf E e^{s(X-\lambda_0)}
          \le \exp\big(\lambda_0(e^s-1-s)\big)
$$
by the elementary symmetric mean inequality on the population of $j_0$ copies of $e^s$ and $n-j_0$ copies of one. Use $s=\pm\lambda_0^{-1/2}$ and bound the fourth power by a constant times the sum of exponentials. Thus by Paley–Zygmund on the square and sign symmetry, the difference exceeds a fixed positive multiple of its standard deviation with probability at least an absolute constant.

To control the entire tile normalize
$$
       M_{ij}=\frac{Z(i,j)}{(n-i)(n-j)},\qquad
       V_{ij}=\mathbf E M_{ij}^2
             =\frac{2ij}{n^2(n-1)(n-i)(n-j)} .
$$
Represent each permutation matrix by two independent random orders of the same $n$ labels, one for the rows, one for the columns, matching identical labels. Order rows and columns from the chosen corner. Let $\mathcal F_{ij}$ reveal the first $i$ row labels and the first $j$ column labels of each permutation. Then $M_{ij}$ is a two-parameter martingale. For fixed $j$, the chance of a new point in the first $j$ columns on exposing one more row is $(j-X(i,j))/(n-i)$ for each count. This gives the martingale identity for their normalized difference, and the same computation applies to columns. Iterating gives $M_{ij}=\mathbf E[M_{IJ}\mid\mathcal F_{ij}]$.

Moreover
$$
 \mathbf E\max_{\rm tile}|M_{ij}-M_{i_0j_0}|^2
    \le16\mathbf E|M_{IJ}-M_{i_0j_0}|^2
    =16(V_{IJ}-V_{i_0j_0})\le C\gamma V_{i_0j_0}.
$$
Indeed conditional expectation onto $\mathcal F_{ij}$ is successive conditioning on the first $j$ columns with all rows known and on the first $i$ rows with all columns known, by independence. For the terminal difference take the maximum of the absolute column-conditional expectations before applying the row-conditional expectation, then apply Doob's $L^2$ inequality twice. The variance comparison follows from the displayed formula since the side lengths are at most $n/2$ and grow by a factor at most $1+\gamma$. Choose $\gamma$ so small that the probability of losing the preceding lower-corner margin is less than half the lower bound for obtaining it. This proves (8).

There are $O(L)$ side intervals. Tiles touching $i>n/R$ or $j>n/R$ number $O(L\log L)$, as do tiles meeting $1\le ij/n\le R$. For tiles with smaller means, grouping by the sum of the two interval indices shows that the sum of $\lambda_1$ over tiles with $\lambda_1\le1$ is $O(L)$, by the geometric series. Thus all omitted tests are covered at total cost $O(L\log L)$ by (8), allowing overlap with the interior. By positive association, (7) changes by at most this cost on restoring all tests. Using (4) proves (1).

See the [source review](PRIOR.md) and [the separate result for typical principal ideals](typical.md).
