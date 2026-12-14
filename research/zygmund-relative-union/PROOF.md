# Relative uniqueness need not survive a union of two closed sets

Research draft.

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with normalized Lebesgue measure. For a decreasing positive sequence $\epsilon_n\to0$, call $E\subseteq\mathbb T$ a $U(\epsilon)$-set if every trigonometric series with coefficients $a_n=O(\epsilon_{|n|})$ converging to zero by symmetric partial sums at every point off $E$ is the zero series.

The question used here is the countable-union question in [Kahane, *Sets of uniqueness and sets of multiplicity*, §7, p. 60 (2002)](https://www.impan.pl/shop/en/publication/transaction/download/product/91848#page=6) and [Kahane, *Studia Math.* 149 (2002), p. 195](https://www.impan.pl/shop/publication/transaction/download/product/90684#page=5), attributed there to [Zygmund (1926)](https://doi.org/10.1007/BF01216766). We use the question as formulated by Kahane, not an independent transcription of the original. The [correction](https://www.impan.pl/shop/publication/transaction/download/product/89318) concerns the proof in the latter paper about full-measure sets, not a result we use.

**Priority and scope.** [Körner, *On the theorem of Ivašev–Musatov II*, Theorem 1.2′ (1978)](https://www.numdam.org/item/10.5802/aif.705.pdf#page=3) already gives a negative answer to the literal union question: for his convex envelope all nonzero admissible distributions have full support on the circle, so two closed arcs cover it. The result below instead makes the union a **proper nowhere-dense** set supporting a nonzero admissible distribution. See also the [positive singular measure companion](POSITIVE.md).

**Theorem.** There is a positive, strictly decreasing, convex sequence $\epsilon_n\to0$ satisfying
$$
 \sum_{n\ge1}\frac{\log(1/\epsilon_n)}{n^2}<\infty ,
 \tag{1}
$$
and two disjoint closed nowhere-dense sets of positive measure, each a $U(\epsilon)$-set, whose union is not a $U(\epsilon)$-set.

Thus the negative answer does not rely on a quasianalytic envelope for which proper closed sets are automatically uniqueness sets and two closed arcs can cover the circle. We construct a nonzero pseudofunction on a proper closed set and force any admissible pseudofunction supported on just one of its two parts to vanish. The choice of envelope matters; we do not assert failure for every prescribed sequence.

## 1. Closed sets and Fourier coefficients

For closed $E$, failure of $U(\epsilon)$ is equivalent to existence of a nonzero distribution $S$ supported on $E$ with $\widehat S(n)=O(\epsilon_{|n|})$. We recall both directions.

If the distribution is so supported, its partial sums tend to zero at each exterior point: in the Dirichlet kernel formula use a smooth cutoff equal to one near the support and zero near the point, absorb the nonsingular denominator into the cutoff, and use that multiplication by a smooth function preserves Fourier coefficients tending to zero by convolution. Conversely, the distribution with the given coefficients is locally the second distributional derivative of the continuous function
$$
 a_0 x^2/2-\sum_{n\ne0}a_n e^{inx}/n^2 .
$$
Its symmetric second difference divided by the squared step $h^2$ multiplies the original series by $(\sin(nh/2)/(nh/2))^2$ (value one at zero). This summation tends to the ordinary symmetric sum wherever the latter exists, by summation by parts and the finite variation of the squared sinc on the positive half-line. Thus on each exterior interval the continuous function has zero symmetric second derivative everywhere. It is affine there: subtract a chord on any compact subinterval, perturb by a small strictly convex quadratic zero at both ends and use impossibility of a positive interior maximum; then reverse signs. Apply to real and imaginary parts. This proves the assertion.

## 2. Stage data

Write $G$ for a finite nonempty union of disjoint open arcs with disjoint closures, of measure less than $1/4$, including neighborhoods of $0$ and $\pi$. A real trigonometric polynomial $P$ of degree at most $M$ and a positive number $q\le1$ satisfy
$$
 \int_G |P|<q/100.
 \tag{2}
$$
All integrations in the circle variable use normalized measure unless specified otherwise. Fix a small collar width $\eta>0$. Write $G^u$ for the open $u$-neighborhood. Choose $\eta$ small enough that the $2\eta$ neighborhoods of endpoints are disjoint, both open semicircles have an open arc off $\overline{G^{2\eta}}$, and
$$
 \int_{G^\eta}|P|<q/80 .
$$
We may decrease $\eta$ further. All constants denoted by $C,c$, or hidden in order notation in §§2–5, can depend on these fixed data, but **not** on the new large parameter $\lambda$ or on the tested distribution.

Set
$$
 N=\lceil\lambda^{9/8}\rceil,\qquad
 \delta=\exp(-\lambda),\qquad
 q'=\lambda\delta .
$$
The envelope on $[M+1,N+1]$ is the line from height $q$ to $q'$.

We construct a real degree-$N$ polynomial $T$ whose $2N$ simple zeros on the circle will specify new deleted intervals. We need small Fourier coefficients at high frequencies **and** control of the amplitudes at the zeros.

## 3. A high-frequency carrier

Choose a smooth real function $h$, $0\le h\le1$, equal to one on $\overline G$, strictly positive throughout $G^{\eta/4}$, zero off it, flat at the outer endpoints of its support. There exists a holomorphic function $H$ on the disk smooth up to its boundary with
$$
 \mathrm{Re}\,H(e^{-ix})=h(x);
$$
take the constant Fourier term and twice the appropriate one-sided terms. Let $D=10(1+\|P\|_\infty)$.

We construct a polynomial $A$ of degree $O(\lambda^{17/16})$ with no zeros on the closed unit disk such that, with $a(x)=|A(e^{-ix})|$,
$$
 a(x)=(1+O(\lambda^{-2}))D\exp(-\lambda h(x)),\qquad
 |A'(e^{-ix})|\le C\lambda\, a(x).
 \tag{3}
$$
Its coefficients $A_j$ satisfy
$$
 \max_j |A_j|\le C\lambda^{-1/3},\qquad
 |A_j|\le C\exp(-c\lambda)\quad(0\le j\le c_0\lambda)
 \tag{4}
$$
for some $c,c_0>0$.

Indeed truncate $H$ at degree $\lceil\lambda^{1/16}\rceil$ to $H_0$, with $C^1$ error $O(\lambda^{-5})$ by smoothness. Approximate $D\exp(-\lambda H_0)$ by its exponential Taylor sum of order $\lceil C_0\lambda\rceil$ with $C_0$ large fixed. The error and derivative error on the closed disk are at most $\exp(-3\lambda)$ by the factorial tail and the uniform $C^1$ bounds for $H_0$. This gives (3) and zero-freeness by Rouché. On the radius-$1/2$ circle $\mathrm{Re}\,H$ is bounded below by a positive constant by the Poisson formula, giving the second part of (4) by Cauchy's estimate.

For the first part we may use $D\exp(-\lambda H)$ on the boundary, with uniform error $O(\lambda^{-4})$. On the closed zero plateaux of $h$, the third derivative of $\mathrm{Im}\,H(e^{-ix})$ has one strict sign. Indeed the conjugate function is up to sign the convolution with $\cot(x/2)$, whose third derivative is strictly negative off the pole. Differentiation of the kernel here is legitimate in the interior of the plateaux; at the endpoints the same strict bound follows by smoothness and continuity, using a fixed positive mass of $h$ away from the pole. Consequently there are finitely many intervals covering those plateaux on which the absolute third derivative is bounded below, with a positive lower bound for $h$ outside the intervals. Take $h$ monotone on the finitely many transition pieces, so $\exp(-\lambda h)$ has uniformly bounded variation. The third derivative van der Corput estimate, with this bounded-variation amplitude and any added linear Fourier phase, gives (4).

Choose a real trigonometric polynomial $B$ as follows. Convolve $1_{\mathbb T\setminus G^{\eta/2}}$ with the integral-one multiple of $(1+\cos x)^m$, $m=\lceil C_1\lambda\rceil$, and multiply by $P$. Then $|B|\le\|P\|_\infty$, and for $C_1$ sufficiently large
$$
 |B|+|B'|\le\exp(-3\lambda)\quad\text{on }G^{\eta/4},
 \qquad |B-P|\le\exp(-3\lambda)\quad\text{off }G^\eta .
$$
These follow from the exponential tail at fixed positive distance of the normalized kernel and its derivative (normalization of $\cos^{2m}(x/2)$ costs $O(\sqrt m)$). In particular $\|B-P\|_1<q/60$ for large $\lambda$, since everywhere $|B-P|\le|P|$.

Define
$$
 T(x)=B(x)+\mathrm{Re}\left(e^{iNx} A(e^{-ix})\right).
 \tag{5}
$$
The high block has frequencies in absolute value between $N-O(\lambda^{17/16})$ and $N$, disjoint from $B$ and above $M$. Hence the Fourier coefficients at $|n|\le M$ change from $P$ by less than $q/60$. At $M<|n|\le N$ we have
$$
 |\widehat T(n)|\le\epsilon_{|n|}/4
 \tag{6}
$$
for the linear envelope of §2 and all sufficiently large $\lambda$. For the $B$ block use the same $L^1$ error, as $\deg B=O(\lambda)=o(N)$ so the envelope there is at least $q/2$. At $N-j$ the envelope is at least $q(j+1)/(2N)$. Use the exponential bound (4) when $j\le c_0\lambda$ and the first bound otherwise, since $\lambda/N\asymp\lambda^{-1/8}$.

## 4. The holes and their costs

Write $T/a=\cos\psi+B/a$ where $\psi=Nx+\arg A(e^{-ix})$. By (3) and zero-freeness,
$$
 \psi'=N+O(\lambda),\qquad \psi(2\pi)-\psi(0)=2\pi N .
$$
We have $|B/a|\le1/4$ and $|(B/a)'|=O(\lambda)$, using the small derivative bound in $G^{\eta/4}$ and the trigonometric Bernstein inequality for $B$ elsewhere. Thus $T$ has exactly $2N$ simple zeros $x_i$, with spacings between $c/N$ and $C/N$: on each passage through $|\cos\psi|\le1/2$ the normalized expression is strictly monotone with derivative of magnitude comparable to $N$, and changes sign. Since $|(\log a)'|\le C\lambda$, for $a_i=a(x_i)$ we have
$$
 |T(x)|\asymp N a_i |x-x_i|\quad\text{when }|x-x_i|\le c/N.
 \tag{7}
$$
Use circle distances here and take $c$ sufficiently small.

Delete intervals centered at the zeros of radii
$$
 r_i=N^{-4}\sqrt{\delta/a_i}.
$$
Let $G'$ be their union with $G$. By (3) the radii are $O(N^{-4})$, and by (7)
$$
 \int_{G'} |T|
 \le C\delta+C\sum_i N a_i r_i^2
 \le C\delta(1+N^{-6})<q'/100 .
 \tag{8}
$$
The old gaps contribute $O(\delta)$ by (3) and the bound for $B$ there. Added measure is $O(N^{-3})$. If needed marginally enlarge the new radii by factors in $[1,2]$ to avoid touching endpoints, preserving these estimates; merge overlapping intervals. Thus (2) is ready for the next stage.

## 5. The obstruction on one semicircle

The following estimate is uniform for either semicircle. Suppose $S$ is a **real** distribution supported in one closed semicircle and off $G'$, satisfying
$$
 |\widehat S(n)|\le1\quad(n\in\mathbb Z),\qquad
 |\widehat S(n)|\le q'\quad(|n|>N).
$$
Write $S_N$ for its symmetric partial sum. We will prove
$$
 \sup_{x\notin G^{\eta/2}} |S_N(x)|\le C\exp(-c\lambda).
 \tag{9}
$$

First, the average of $S_N$ against any integral-one smooth bump of a fixed nonnegative shape at scale $r\le1$ supported off $\mathrm{supp}\,S$ has absolute value at most $C q'/r$: the integral against $S$ vanishes, and the Fourier $\ell^1$ norm of the bump is $O(1/r)$ by rescaling and smoothness. In a fixed closed arc $I$ of positive length in the opposite *open* semicircle off $\overline{G^{2\eta}}$, this and $\|S_N'\|_\infty\le C N^2$ give
$$
 \sup_I|S_N|\le C N\sqrt{q'}
 \tag{10}
$$
by using scale $\sqrt{q'}/N$.

Since the $2N$ zeros exhaust the roots of the polynomial obtained by multiplying $T$ by $z^N$, $z=e^{ix}$, there is an exact partial fraction identity
$$
 \frac{S_N(x)}{T(x)}=b+\sum_{i=1}^{2N} b_i \cot((x-x_i)/2).
 \tag{11}
$$
Indeed each cotangent is $i(z+e^{ix_i})/(z-e^{ix_i})$ and the rational quotient has no pole at zero or infinity. Set $R=\max_i N |b_i|$. On $I$ there is a set of length bounded below independently of $\lambda$ on which $|T|\ge c$ and the distance to all roots is at least $c/N$: use the passages with $|\cos\psi|\ge3/4$. On this set the cotangents in (11) have sum of absolute values $O(N\log N)$ by root spacing. Hence
$$
 |b|\le C(N\sqrt{q'}+R\log N).
 \tag{12}
$$

In the interval $x_i+[r_i/3,2r_i/3]$ there is a point with $|S_N|\le C q'/r_i$ by the bump test and real continuity. At that point $|T|\ge c N a_i r_i$ by (7), the $i$th cotangent has magnitude at least $c/r_i$, and the sum of absolute values of all others is $O(N\log N)$. Therefore
$$
 N|b_i|\le C\frac{q'}{a_i r_i}
       +C N r_i(|b|+R\log N)
   = C\lambda N^4\sqrt{\delta/a_i}
       +C N r_i(|b|+R\log N),
 \tag{13}
$$
where constants can be enlarged. Since $a_i\ge c\delta$ and $Nr_i\le C N^{-3}$, (12) lets us absorb the term in $R$ after maximizing (13), proving $R+|b|\le C N^6$. Substitution back in (13) gives
$$
 N|b_i|\le C\exp(-c\lambda)\quad(x_i\notin G^{\eta/4}),
 \tag{14}
$$
because $a_i\ge c$ there. The simultaneous estimate in (13) is important: an absolute derivative bound alone need not give the required accuracy at a root of tiny amplitude.

Let $H_*(z)$ be the rational function consisting of $b$ and just the terms of (11) with $x_i\in G^{\eta/4}$. It is holomorphic in the disk. By (10), (11), (14) it is exponentially small on the positive-length subset of $I$ just described. Also
$$
 \int_{\mathbb T}\log^+|H_*(e^{ix})|\,dx=O(\log N),
$$
since the partial fractions give a polynomial-in-$N$ bound divided by the minimum of one and the distance to the nearest pole, and the set within distance $u$ of any pole has measure $O(Nu)$. By the Poisson inequality for $\log|H_*|$, for any fixed $\rho<1$ the function is exponentially small throughout $|z|\le\rho$: the Poisson kernel there is bounded above and bounded away from zero, and $\log N=o(\lambda)$. The inequality with boundary poles follows also by factoring the rational function: each boundary factor $\log|z-e^{ix_i}|$ is the Poisson integral of its integrable boundary values. The zero function needs no argument.

For $x\notin G^{\eta/2}$ a fixed neighborhood of $e^{ix}$ is free of these poles, uniformly in $x$, so $H_*$ has a polynomial bound there. Choose $h_0>0$ sufficiently small depending on $\eta$. Apply the three-circles theorem at $(1-h_0)e^{ix}$ with radii $h_0/2,h_0,2h_0$, using $\rho=1-h_0/2$ on the innermost disk. This gives exponential smallness at $e^{ix}$. Finally $T$ is bounded and every $T(x)\cot((x-x_i)/2)$ is $O(N)$ uniformly, by $\|T'\|_\infty=O(N)$ and the root at $x_i$. Multiplying (11) back and using (14) proves (9).

## 6. Induction and the envelope

Start with $P_0=1$, $N_0=0$, $q_0=1$ and two tiny open gaps $G_0$ around $0,\pi$ satisfying (2). At stage $j\ge1$ use $G=G_{j-1}$, $P=P_{j-1}$, $M=N_{j-1}$ and $q=q_{j-1}$. The outputs are $P_j=T$, $G_j=G'$, $N_j=N$, $q_j=q'$. Make the following choices in order.

* First choose $\eta=\eta_j$ as in §2, with
$$
 (1+\#\partial G)(2M+1)\eta\le 2^{-j}.
 \tag{15}
$$
Choose smooth functions $\chi_w$ for $w\in\partial G$, translates of a common fixed bump rescaled to width $\eta$, equal to one up to distance $\eta/2$ and zero at distances at least $\eta$. On $\mathbb T\setminus G$ put $\phi=1-\sum_w\chi_w$ and put $\phi=0$ on $G$. This is smooth, vanishes on $G^{\eta/2}$, and $\phi+\sum_w\chi_w=1$ on a neighborhood of the complement of $G$.
* Now take $\lambda=\lambda_j$ sufficiently large that all stage estimates hold. Require $q_j<q_{j-1}/4$, $N_j\ge2N_{j-1}+2$, $\lambda_j/N_j<2^{-j}$ and $q_j\|\widehat\phi\|_1<2^{-j}$. Make the right side of (9) smaller than $2^{-j}$ for either choice of semicircle. Require the increase in gap measure to be less than $2^{-j-4}$ and the magnitude of the negative slope of the new envelope segment to be smaller than that of the preceding one, if any. All these conditions hold for sufficiently large $\lambda_j$, since the earlier data and $\eta_j$ are fixed before the new parameter is chosen.

The gaps remain of measure less than $1/4$. There are $O(N_j)$ endpoints since at most $2N_j$ intervals are added and the degrees at least double. The sequence obtained by sampling the linear interpolation between $(N_j+1,q_j)$, $j\ge0$, is positive, strictly decreasing and convex, tending to zero; one may set $\epsilon_0=2$. It satisfies (1): on the first half of each interpolation interval the logarithm is bounded by $\log(2/q_{j-1})$, on the second by $\lambda_j$. The contributions are $O(\log(2/q_{j-1})/(N_{j-1}+1)+\lambda_j/N_j)$, summable by construction.

## 7. Nonuniqueness and the two uniqueness sets

Let $K=\mathbb T\setminus\bigcup_j G_j$. It is closed, nowhere dense and has positive measure on each semicircle: the measure bound gives positivity, and the mesh of the deleted root centers tends to zero by §4 (at any fixed stage data we may also require mesh $<2^{-j}$ when choosing $\lambda_j$). It splits into two disjoint compact sets by the two semicircles, since $G_0$ contains neighborhoods of the ends.

The polynomials $P_j$ converge distributionally to a nonzero distribution $T_\infty$. Indeed each existing Fourier coefficient changes by less than $q_{j-1}/60$ at step $j$, so the constant term stays within $1/10$ of one; new coefficients satisfy (6). For $N_{j-1}<|n|\le N_j$ the total subsequent change is at most $\sum_{\ell\ge j} q_\ell/60 < q_j/40\le \epsilon_{|n|}/40$. These bounds give coefficientwise convergence, uniform boundedness of coefficients and $|\widehat T_\infty(n)|=O(\epsilon_{|n|})$. By (8) and monotonicity of the gaps the support is contained in $K$. Thus $K$ is not a $U(\epsilon)$-set.

In contrast, suppose a distribution $S$ with the required coefficient bound is supported on one of the two parts. We may take real or imaginary parts, then rescale so that $|\widehat S(n)|\le\min(1,\epsilon_{|n|})$ everywhere. At stage $j$ this gives the hypotheses of §5. For any Fourier index $\ell$, using the cutoff $\phi$ chosen in §6,
$$
 |\widehat{\phi S}(\ell)|\le
 \|\phi S_{N_j}\|_1+ q_j\|\widehat\phi\|_1\le 2^{1-j}
$$
by (9), taking the bumps between zero and one. On the other hand the rescaled endpoint bumps satisfy $\|\widehat\chi_w\|_\infty\le C\eta$ and $\|\widehat\chi_w\|_1\le C$ with absolute constants; the latter follows by summing $C\eta(1+\eta |n|)^{-2}$. Splitting the convolution at $|n|\le M=N_{j-1}$ for the coefficients of $S$ gives
$$
 \sum_w|\widehat{\chi_w S}(\ell)|
 \le C\,\#\partial G\,\big((2M+1)\eta+q_{j-1}\big)=o(1)
$$
by (15) and $(N_{j-1}+1)q_{j-1}\to0$. Since the cutoffs sum to one near the support, $\widehat S(\ell)=0$. This holds at every index, proving uniqueness for both parts by §1. $\square$
