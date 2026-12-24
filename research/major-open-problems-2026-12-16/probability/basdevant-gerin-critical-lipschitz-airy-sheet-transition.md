# Both critical aspect ratios in Lipschitz-constrained Poisson last passage

[Basdevant–Gerin, Ann. IHP Probab. Stat. 58 (2022), 1849–1868](https://doi.org/10.1214/21-AIHP1220) explicitly exclude the two aspect equalities in Theorem 5 and state in [the first concluding remark](https://arxiv.org/pdf/2001.06290v2#page=21) that it is not clear whether the cube-root fluctuation scale persists there. We give both named critical limits and the full window of that scale. This is a separate companion to the exact logarithmic shift in their two strict noncentral phases, not an assertion about fluctuations around that shift. We use the existing Poisson-to-landscape convergence and uniform Poisson LPP tails, and do not claim a new special-function formula for the limiting law. A targeted search for the critical aspect in this precise model did not find an earlier resolution.

## 1. Critical parallelograms and the limiting field

Use space–time coordinates $(x,y)$ with $x$ time and Poisson intensity one. A chain admits a 1-Lipschitz graph through its points, equivalently it is increasing in $((x+y)/\sqrt2,(x-y)/\sqrt2)$. Write $L((s,p),(t,q))$ for the unrestricted count from these endpoints, with incomparable pairs having value $-\infty$. Let $T=\sqrt2 N$, $B_N=\sqrt2 N^{2/3}$, fix $c\ge1$, and let $M_N(h)$ be the largest chain count in
$$
D_N(h)=\{0\le x\le T,\ -cx\le y\le h B_N+c(T-x)\}.
$$
For each $h_N\to h\in\mathbb R$,
$$
\frac{M_N(h_N)-2N}{N^{1/3}}\ \Rightarrow\
\mathcal H(h):=\max_{p\ge0,\ q\le h}\mathcal L(p,0;q,1).
\tag{1}
$$
The limit is finite and nondegenerate. In fact the convergence holds as a process in $h$ on compact intervals (in the uniform metric under a coupling in probability, hence in distribution in Skorokhod $J_1$ there). Here $\mathcal L$ is the usual directed landscape, with its parabola included.

Define
$$
\widehat W_N(p,q)=N^{-1/3}\left[L((0,B_Np),(T,B_N q))-2N\right].
$$
The unscaled upright coordinates of its two boundaries are $(N^{2/3}p,-N^{2/3}p)$ and $(N+N^{2/3}q,N-N^{2/3}q)$. Thus [Dauvergne–Virág, arXiv:2104.08210v4, (1.8) and Cor. 13.12](https://arxiv.org/pdf/2104.08210v4#page=106) give compact uniform convergence in distribution of $\widehat W_N$ to the time-$0$ to time-$1$ slice of $\mathcal L$. Their PNG convention uses intensity two with space–time coordinates $(x/\sqrt2,y/\sqrt2)$, whereas our $(x,y)$ intensity is one, accounting for the $\sqrt2$ in $T,B_N$. The one-point square parameter for spacetime difference $(d,v)$ is $\sqrt{(d^2-v^2)/2}$; in particular the local parabola in these exact scales is $-(p-q)^2$.

## 2. Uniform endpoint localization for the half-lines

For any fixed $H<\infty$ we claim the supremum of $\widehat W_N(p,q)$ over $p\ge-H,\ q\le H$ is, with probability tending to one uniformly as $R\to\infty$ after $N\to\infty$, attained with $|p|,|q|\le R$. More quantitatively, in the complement of that box all these pairs have $\widehat W_N(p,q)\le-c_1R^2$ except on probability $o_N(1)+C e^{-c_2R^3}$ for $R$ sufficiently large. To verify the latter, cover successive annuli $j\le\max(|p|,|q|)\le j+1$ by $O((j+2)^2)$ unit endpoint boxes. The two opposed half-line constraints imply $|p-q|\ge j-H$. [Hammond–Sarkar, Theorem 2.3](https://math.berkeley.edu/~alanmh/papers/HolderPoissonianLPP.pdf#page=9), at times 0 and 1 and with its parameter $s=j^2/16$, gives box failure probability $C e^{-c j^3}$ for the centered-plus-parabola upper bound. Its endpoint range is $|p|,|q|\le C_0^{-1}(j^2/16)^{1/4}N^{1/6}$; hence all relevant boxes are allowed for $j_0(H)\le j\le c_0N^{1/3}$ with small fixed $c_0>0$. On a good box the upper bound is $-(j-H)^2+j^2/16<-c_1j^2$. If needed, for real $N$ pad the final time to $\sqrt2\lceil N\rceil$ at the same physical height, so the integer version applies at spatial coordinates multiplied by $(N/\lceil N\rceil)^{2/3}$, with center error $O(1)/N^{1/3}$; it changes no bound except its constants.

For the remaining $j\ge c_0N^{1/3}$ the *physical* endpoint separation is at least $cT$. All comparable pairs under the two half-line constraints have physical heights $O_H(T)$, since their difference cannot exceed $T$. Replace each such pair by deterministic brackets at the nearest integer heights, the left two time units before 0 and the right two after $T$. Their rectangles dominate by comparability, and by the square parameter just computed the shape has an order-$T$ deficit from $2N$ uniformly. For $O_H(T^2)$ bracket pairs the Poisson right tail is then at most $C e^{-cT}$ each. This follows directly from [Löwe–Merkl, Theorem 1.3](https://pure.tue.nl/ws/files/3380521/553767.pdf#page=7), whose expression is uniform in the aspect through the square parameter: if that parameter is $s\le CT$, exceeding $2s+v$ has upper bound $C\exp(-c v^{3/2}/\sqrt{T+v})$ for $v/T^{1/3}\to\infty$. In detail, their exponent at integer threshold $\ell$ is $-2\ell[\operatorname{arcosh}(\ell/(2s))-\sqrt{1-(2s/\ell)^2}]$, and the bracket is at least $c(1-2s/\ell)^{3/2}$; the prefactor is bounded whenever $(\ell-2s)/\ell^{1/3}\to\infty$. The $s=0$ case is deterministic. Thus neither degenerate rectangles nor large endpoints evade the cutoff. The same compact-annulus bounds pass by compact convergence to $\mathcal L$, giving a.s. coercivity on all opposed half-lines on each compact interval of $h$. In comparing maxima, a fixed finite endpoint pair such as $(0,-H-1)$ lies in every domain $p\ge0,q\le h$ with $|h|\le H$, and its normalized passage value is tight; hence the quantitative outer bound suffices for localization uniformly over $h$ and small perturbations of the two boundary heights.

## 3. The actual observation domain and the matching limit

If $p\ge0$ and $q\le h$, every admissible path from $(0,B_N p)$ to $(T,B_N q)$ lies in $D_N(h)$: the start forces $y(x)\ge-x\ge-cx$, and the end forces $y(x)\le hB_N+(T-x)\le hB_N+c(T-x)$. This gives the lower half-line inequality for the normalized $M_N(h)$.

For the upper inequality, for each fixed $H$ we can exclude with probability $1-o(1)$ every near-shape chain in any $D_N(h)$, $|h|\le H$, whose first time or last missing time is $>T^{1/2}$. Indeed all candidate points lie in a bounded-multiple-of-$T$ box. Round first and last coordinates to deterministic integer grids, moving their times out by at most three units to dominate both in the time order. There are $O_H(T^4)$ bracket pairs, and the shape value for each offending pair is at most $2N-\sqrt2\,T^{1/2}+O(1)$ because its time span is at most $T-T^{1/2}+O(1)$. The right-tail bound in §2 defeats all pairs for the score threshold $2N-T^{1/2}/2$. On the other hand a fixed endpoint pair $(0,-H-1)$ gives a path lying in every $D_N(h)$ with $|h|\le H$ and has score $2N+O_{\mathbb P}(N^{1/3})$. Therefore an optimal chain begins by $T^{1/2}$ and ends after $T-T^{1/2}$ uniformly over $|h|\le H$ with probability tending to one. Its first height is at least $-cT^{1/2}$, its last at most $hB_N+cT^{1/2}$. Extend it horizontally at these heights to time 0 and $T$ in the full plane. Thus the upper is an unrestricted half-line maximum with $p\ge-\epsilon_N,\ q\le h+\epsilon_N$, where $\epsilon_N=cT^{1/2}/B_N=o(1)$.

Use §2 to restrict both the lower and upper maxima to fixed compact spatial boxes, with uniformly small error by increasing the box. In a compact box, sheet convergence and the continuity of the limiting field give convergence of the two suprema, including the moving endpoint bounds; the admissible rectangles in $(p,q)$ converge in Hausdorff distance, uniformly on $|h|\le H$. This proves (1). For the process assertion, use the compact convergence coupling for the sheets, extended by sampling the underlying observations conditionally on their sheet; the cutoff probabilities and inequalities retain their marginal bounds. The limiting maxima are continuous in $h$ because on each compact interval the a.s. coercivity allows restriction to one sample-dependent compact spatial box. The finite Poisson count process is right-continuous in $h$ under the closed-domain convention, with finitely many jumps on each compact interval; uniform errors under the coupling are measurable by evaluation on a countable dense set and endpoints. Finally $\mathcal H(h)\ge\mathcal L(0,0;h,1)$, a GUE Tracy–Widom variable shifted by $-h^2$, which has unbounded upper support. Together with a.s. finiteness this gives nondegeneracy.

## 4. Original critical aspect equalities

In Basdevant–Gerin's $[0,at]\times[0,b_t t]$ model with slope cone $0\le\alpha<\beta<\infty$, put $m=(\alpha+\beta)/2$. The map
$$
X=\sqrt{(\beta-\alpha)/2}\,x,\qquad
Y=\sqrt{2/(\beta-\alpha)}(y-mx)
$$
has determinant one and converts the admissible cone to the space–time 1-Lipschitz cone. The image is $D_N(h_t)$ with
$$
N=\frac{a\sqrt{\beta-\alpha}}{2}\,t,\qquad
c=\frac{2m}{\beta-\alpha}\ge1,\qquad
h_t=\frac{\sqrt{2/(\beta-\alpha)}(b_t-ma)t}{\sqrt2\,N^{2/3}} .
$$
Thus the upper equality $b/a=m$ gives (1) with $h=0$ and the leading center $2N=t f^{\alpha,\beta}(a,b)$ of their Theorem 2. Varying $b_t-ma$ at order $t^{-1/3}$ gives the full window (1). For the lower equality $b/a=2/(1/\alpha+1/\beta)>0$ swap axes and replace the slope bounds by $(1/\beta,1/\alpha)$ to obtain the same theorem and limit $\mathcal H(0)$, with the corresponding window. The same proof allows either side length to vary with a positive finite limiting value and uses its actual $N$ in the center. This leaves no aspect-ratio gap in the order or the limiting law on the two critical lines; the true smaller fluctuations about the logarithmically corrected center in the strict outer phases are a different problem.