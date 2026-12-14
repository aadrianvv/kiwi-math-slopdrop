# The spectral gap and edge expansion of short affine maps on a prime field

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r087.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Let $p$ be a large prime, $2\le K<p$, and let $g$ be uniform on the list
$$
 x\longmapsto ax+b\quad(1\le |a|\le K,\ |b|\le K)
$$
acting on $\mathbb F_p$, counting integer parameter pairs. Put $L=\log p$. For $s=1,2$ define
$$
 R_s(K,p)=
 \begin{cases}
 (K/L)^s /\log K,&K\le L,\\
 \min\{1,(1+\log(K/L))/\log K\},&K>L .
 \end{cases}
$$
Consider the averaged expansion and spectral quantities
$$
 h=\inf_{0<|A|\le p/2}\mathbf E_g\frac{|A\triangle gA|}{|A|},
 \qquad
 \lambda=\inf_{f\perp1,\ \|f\|_2=1}\mathbf E_g\|f\circ g-f\|_2^2.
$$
The second quantity is a fixed multiple of the Poincaré gap of the lazy walk using $g$ and $g^{-1}$ equally, and $h$ is a fixed multiple of its conductance.

**Theorem.** Uniformly in $p,K$ we have
$$
 h\asymp R_1(K,p),\qquad \lambda\asymp R_2(K,p).
$$
If the average is replaced by the maximum over the same list, then
$$
 h_{\max}\asymp\min(1,K/L),\qquad
 \lambda_{\max}\asymp\min(1,K/L)^2 .
$$
For each set bound one may require $|A|=\lfloor p/2\rfloor$. All constants are absolute. Thus almost invariance on average is possible precisely when $K\le(\log p)^{1+o(1)}$, while simultaneous almost invariance requires $K=o(\log p)$. At $K\sim\log p$ the averaged gap and conductance both have order $1/\log\log p$ despite the constant worst-map obstruction.

## Prior work and scope

The simultaneous qualitative question is [Green, Problem 90](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=42). [Ma, Tang and Xu, Theorem 1.2](https://arxiv.org/pdf/2605.13454#page=1) already solved it, with nonzero slopes. The estimate for $h_{\max}$ here gives the sharp order of dependence asked for in [their Remark 1.3](https://arxiv.org/pdf/2605.13454#page=2). The averaged estimates address a separate question. The integers $a,b$ are sampled before reduction modulo $p$, so coincidences count with multiplicity.

We use their Fourier-mass and prime-valuation perspective ([§2](https://arxiv.org/pdf/2605.13454#page=3)), as well as the idea of prime-exponent boxes and independent random seeds ([§3](https://arxiv.org/pdf/2605.13454#page=8)). Here the base-$a$ translation argument preserves the linear set cost and works slope by slope. The constructions use different widths for the averaged bounds and a rare-mark test in place of a majority vote. We do not claim novelty for the qualitative threshold or for the valuation method.

[Manners's question](https://mathoverflow.net/questions/91657/is-it-known-that-f-p-times-ltimes-f-p-f-p-is-not-a-relative-expander-fa) concerns bounded-size subsets, answered negatively by [Tao](https://mathoverflow.net/questions/91657/is-it-known-that-f-p-times-ltimes-f-p-f-p-is-not-a-relative-expander-fa/91675). The [sparse construction](../../../partials/r064-sparse-relative-expanders/PROOF.md) varies the choice of the family and is not the full-list optimization studied here.

## A frequency budget from base expansions

Use counting measure for the norm. In the spectral problem put $d(g)=\|f\circ g-f\|_2$. In the set problem put $f=(1_A-|A|/p)/\sqrt{|A|(1-|A|/p)}$ and $d(g)=\|f\circ g-f\|_2^2$, which is within a factor two of $|A\triangle gA|/|A|$. In both cases $d$ is subadditive under composition and invariant under inversion. Write
$$
 \eta_a=\left(\mathbf E_{|b|\le K} d(x\mapsto ax+b)^s\right)^{1/s},
$$
using $s=1$ for sets and $s=2$ for the spectral problem.

For each fixed $a$, all translations by $|c|\le K$ have cost $O(\eta_a)$. Compare the maps with offsets $b+c$ and $b$ over all $b$ for which both offsets are allowed, then average the triangle inequality. At least half the interval of offsets remains. Hence dilation by $a$ and each map $x\mapsto ax+b$ with $|b|\le K$ also cost $O(\eta_a)$.

Fix $2\le a\le K$ and an integer $j\ge1$. With $Q=a^j$, every translation by $t/Q\pmod p$, $0\le t<Q$, costs $O(j\eta_a)$. Compose $j$ maps with the successive base-$a$ digits of $t$ as offsets, then undo the dilation by $Q$. This controls all needed translations at once without iterating estimates on Fourier mass.

Let $\mu(r)=|\widehat f(r)|^2$ using the unitary Fourier transform and centered representatives $|r|\le(p-1)/2$. This is a probability measure with $\mu(0)=0$. Parseval and averaging over $t$ show
$$
 \mu\{r:Q\nmid r\}\ll (j\eta_a)^s. \tag{1}
$$
Indeed, for such an $r$, let $u$ represent $r/Q\pmod p$ in the centered interval. Then $Qu-r$ is a nonzero multiple of $p$, implying $|u|\ge p/(2Q)$. Consequently
$$
 \left|\frac1Q\sum_{t=0}^{Q-1}e^{2\pi i tu/p}\right|
 \le \frac1{Q\sin(\pi/(2Q))}\le1/\sqrt2 .
$$
The corresponding averaged multiplier for squared displacement is bounded below by an absolute positive constant. Here squared displacement is $d$ for sets and $d^2$ for the spectral problem. This works even for $Q>p$.

For each prime $q\le K$ put $w_q=\mathbf E_\mu v_q(|r|)$. We obtain
$$
 \sum_{q\le K}w_q\log q\le L,\qquad
 \eta_a\gg\frac1{1+w_q}\quad(q\mid a,\ 2\le a\le K).             \tag{2}
$$
Indeed the first inequality is factorization, and taking $j=\lceil 2w_q+1\rceil$ in (1) leaves at least half the mass outside multiples of $Q$. The prime number theorem now gives $\max_a\eta_a\gg\min(1,K/L)$.

## The average lower bound

Primes $q$ in $(\sqrt K,K]$ have disjoint sets of multiples in $[1,K]$. Thus
$$
 \mathbf E_g d(g)^s\gg\sum_{\sqrt K<q\le K}\frac1{q(1+w_q)^s}.           \tag{3}
$$
Just the primes $K/2<q\le K$ (using the prime 2 separately for small $K$) give by Jensen and (2) a bound
$$
 \gg \frac1{\log K}\left(1+\frac{L}{K}\right)^{-s}.
$$
Indeed their count is $\asymp K/\log K$ and their average $w_q$ is $O(L/K)$. This suffices up to $K\le C L$ for any fixed absolute $C$.

For larger $K$ take disjoint dyadic intervals $(x/2,x]$ inside $(\max(\sqrt K,C_0L),K]$ with $x=K,K/2,\ldots$. By (2) at least half their primes have $w_q\le1$ if $C_0$ is a sufficiently large absolute constant. Each contributes $\gg1/\log K$ to (3) after summing over the interval. Together with the preceding bound, the number of contributions is $\gg1+\min(\log(K/L),\tfrac12\log K)$, proving the lower bounds.

## Exponent boxes

It suffices to construct the matching average examples for $K\le L^2$, and the matching simultaneous examples for $K\le L$, as the remaining rates are bounded below by constants. In the average case take $T=\min(K,\lfloor L\rfloor)$, and define positive integer widths for primes $q\le T$ by
$$
 S_s=\sum_{q\le T} q^{-1/(s+1)}(\log q)^{s/(s+1)},\quad
 n_q=1+\left\lfloor\frac{L}{16 S_s(q\log q)^{1/(s+1)}}\right\rfloor.
$$
Use the multiplicative box
$$
 D=\left\{\prod_{q\le T}q^{e_q}:0\le e_q<n_q\right\}.
$$
By construction $\max D\le p^{1/16}$. Say $a$ is bad if $|a|$ has a prime factor exceeding $T$. Then
$$
 \Pr(a\text{ bad})\le\sum_{T<q\le K}\frac1q
 \ll R_s(K,p),
$$
by dyadic subdivision and prime counting when $K>L$. Furthermore
$$
 \mathbf E_a\sum_{q\le T}\frac{v_q(|a|)^s}{n_q^s}
 \ll\sum_{q\le T}\frac1{q n_q^s}
 \ll \frac{S_s^{s+1}}{L^s}
 \ll \frac{T^s}{L^s\log T}\ll R_s(K,p).                      \tag{4}
$$
Here $\mathbf E_a v_q(|a|)^s\ll1/q$ by summing $\Pr(v_q\ge j)\le q^{-j}$, and prime counting gives $S_s\ll T^{s/(s+1)}/(\log T)^{1/(s+1)}$.

For a simultaneous example use $T=K$ and instead set
$$
 n_q=1+\left\lfloor\frac{L}{16\pi(K)\log q}\right\rfloor .
$$
Again $\max D\le p^{1/16}$. There are no bad slopes and for every slope,
$$
 \sum_{q\le K}\frac{v_q(|a|)}{n_q}\le16\pi(K)\log K/L\ll K/L.             \tag{5}
$$
In particular the sum with squared terms is $O((K/L)^2)$.

## Spectral examples

On each exponent interval $0\le e<n_q$ take the positive unit vector proportional to $\sin(\pi(e+1)/(n_q+1))$, extended by zero to all integers. Its distance in $\ell^2$ from its unit translate is $O(1/n_q)$, by the sine addition formula or the first Dirichlet eigenvalue of the interval. The tensor product gives positive unit coefficients $c_u$ indexed by $D$. Take the real mean-zero unit function
$$
 f(x)=(2/p)^{1/2}\sum_{u\in D} c_u\cos(2\pi ux/p).
$$
For a good slope the squared displacement under dilation by $a$ is bounded by
$$
 C\sum_{q\le T} v_q(|a|)^2/n_q^2 .
$$
Indeed, dilation translates the exponents and the inner product factors over coordinates, each factor in $[0,1]$. Use $1-\prod t_i\le\sum(1-t_i)$ and the triangle inequality for translating each vector repeatedly. There is no modular aliasing since $K\max D<p/2$. Negative slopes act identically by evenness. Translation by $|b|\le K$ costs squared norm $O((K\max D/p)^2)$ by the frequency support. For bad slopes use the trivial bound four. Equations (4) and (5) now give both desired upper bounds.

## Set examples

Use the box for $s=1$. Put $B=\lfloor p^{1/8}\rfloor$ and let $\mathcal F$ consist of the $H=2|D|(2B+1)$ distinct maps
$$
 x\longmapsto u x+v,\qquad u\in D\cup(-D),\quad |v|\le B.
$$
For a good affine generator $g(x)=ax+b$,
$$
 \frac{|\mathcal F\triangle(\mathcal F\circ g)|}{H}
 \ll\sum_{q\le T}\frac{v_q(|a|)}{n_q}+\frac{K\max D}B .               \tag{6}
$$
The slope overlap is the overlap of a box with its exponent translate. The offset for a surviving slope shifts by $ub$. For bad slopes use two.

Independently mark each element of the field with probability $1-2^{-1/H}$. Let $A$ consist of those $x$ for which no image $f(x)$ with $f\in\mathcal F$ is marked. All but $O(H^2)$ points have $H$ distinct images since two distinct affine maps agree at most once. Thus $\mathbf E|A|=p/2+O(H^2)$. Membership at $x$ and $g(x)$ differs only if a map in the symmetric difference in (6) hits a mark, so
$$
 \mathbf E|A\triangle g A|\ll p\,|\mathcal F\triangle(\mathcal F\circ g)|/H.
$$
Changing one mark changes $|A|$ by at most $H$, and any displacement count by at most $2H$. Since $H\ll p^{3/16}$, bounded differences at deviation $p^{7/8}$ and a union bound over $O(K^2)$ generators guarantee a realization satisfying all those upper estimates up to $p^{7/8}$ simultaneously, with size within $O(p^{7/8})$ of $p/2$. Change $O(p^{7/8})$ elements to obtain size $\lfloor p/2\rfloor$ exactly. The resulting normalized error, including the offset term, is negligible compared with either rate under consideration. Applying (4) or (5) to (6) proves the set bounds.

See the [sparse construction](../../../partials/r064-sparse-relative-expanders/PROOF.md) and [prior comparisons](../../../partials/r064-sparse-relative-expanders/affine-prior.md).
