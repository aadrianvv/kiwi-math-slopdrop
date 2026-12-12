# An integral test for Halton–Kronecker discrepancy

Fix pairwise coprime integer bases $b_1,\ldots,b_s\ge2$ and $t\ge1$, with $s\ge1$ and $d=s+t$. For $\alpha\in[0,1)^t$ consider
$$
 z_n=(\phi_{b_1}(n),\ldots,\phi_{b_s}(n),\{n\alpha\}),\qquad n=0,1,\ldots,
$$
where $\phi_b$ reflects the base-$b$ digits across the radix point. Write $D_N^*$ for the star discrepancy of the first $N$ points. All logarithms are base two. We take $D_N^*$ normalized by $N$. The results apply also to the discrepancy over arbitrary axis-parallel boxes, since the two discrepancies differ by at most a fixed dimension-dependent factor.

**Theorem.** For every nondecreasing $\psi:\mathbb N\to[1,\infty)$, almost surely in $\alpha$,
$$
 \limsup_{N\to\infty}
 \frac{N D_N^*}{(\log N)^d\psi(\lfloor\log\log N\rfloor)}
 =
 \begin{cases}
 0&\sum_m1/\psi(m)<\infty,\\
 \infty&\sum_m1/\psi(m)=\infty.
 \end{cases}
$$
This includes [Larcher (2014), Open Problem 11](https://arxiv.org/abs/1407.2380), and gives the analogue of Beck's 1994 integral test for ordinary Kronecker sequences. The proof of the upper bound also works when $s=0$. The one-dimensional prime-base resonance needed for the specific lower bound in Problem 11 already follows from Bugeaud–Haynes–Velani. See the [historical notes](supporting/hybrid/sources.md). Section 5 treats a separate finite question.

## 1. A deterministic smoothing estimate

Write $X=2^L$ with $L$ an integer. Let $R(h)=\prod_{j=1}^t\max(1,|h_j|)$, $W(u)=\min(u,u^2)$. Uniformly over $0\le M\le X$, shifts $z$ and rectangular boxes $Q$ in the torus, for a rotation by $\beta$ we claim
$$
 \left|\sum_{n<M}1_Q(z+n\beta)-M|Q|\right|
 \ll (1+L)^t+
 \sum_{0<\|h\|_\infty\le C X}
 W\left(\frac1{R(h)\|h\cdot\beta\|}\right). \tag{1}
$$
Here $\|x\|$ denotes distance to the nearest integer. Constants may depend on the fixed dimensions and bases.

In each variable write the interval indicator $g$ as a sum of dyadic approximations up to any cutoff $K$,
$$
 g=f_0+\cdots+f_K+(g-g*J_{2^K}),\qquad
 f_0=g*J_1=\int g,\quad f_k=g*(J_{2^k}-J_{2^{k-1}}).
$$
Take $J_H$ to be the square of the Fejér kernel of order $H$, normalized to integral one. For $k>0$, $H=2^k$, $f_k$ has mean zero, frequencies $|h|\le 2H$, coefficients $O(H^{-1})$ and is bounded pointwise by a constant times
$$
 \sum_{u\text{ endpoint of }g}(1+H\|x-u\|)^{-3}.
$$
The same pointwise bound applies to the remainder at scale $H$. Indeed $J_H(x)\ll H(1+H\|x\|)^{-4}$ by the sine formula, and only the tail beyond the nearest endpoint contributes to the smoothing error. Integrating gives the coefficient bound.

Expand the product successively, cutting off variable $j$ at $K=L-\sum_{i<j}k_i$ and leaving subsequent variables unexpanded on a remainder branch. Thus each full product has $H_j=2^{k_j}$ with $P=\prod H_j\le X$. Each remainder uses $P=X$, taking subsequent scales one. There are $O((1+L)^t)$ terms. Every term in absolute value is bounded by a constant times a product of the preceding localized envelopes (constant in variables of scale one), and has integral in absolute value $O(1/P)$. All full products have mean zero apart from the constant $|Q|$.

We record a uniform bound for summing the envelope on any interval of at most $P$ integer times,
$$
 \ll 1+\sum_{0<\|h\|_\infty,\ |h_j|\le 2H_j}
          \min(1,(P\|h\cdot\beta\|)^{-2}). \tag{2}
$$
Partition each circle into $O(H_j)$ arcs of length at most $1/(2H_j)$. Use $2H_j$ equal arcs, so the sum of the suprema of the envelope over all product cells is bounded. The count in any such cell admits the displayed bound. Majorize its indicator by a constant times the product of Fejér kernels of orders $H_j$ centered on the arcs and divided by $H_j$ (they are bounded below after division on those arcs). Majorize the time interval by a constant times a translated triangular window $(1-|n|/(2P))_+$. Its Fourier transform is $O(P\min(1,(P\|x\|)^{-2}))$ by the Fejér formula, whereas the spatial coefficients are $O(1/P)$. This proves (2).

Apply (2) directly to the remainders. For each nonconstant full product replace the time indicator $1_{[0,M)}$ by its convolution on the integers with the probability kernel $P^{-1}(1-|n|/P)_+$. The error is supported on two boundary intervals of length $O(P)$ and covered by (2). The smoothed sum by Fourier expansion is bounded by
$$
 C\sum_{0<\|h\|_\infty,\ |h_j|\le 2H_j}
 \frac{\min(1,(P\|h\cdot\beta\|)^{-2})}{P\|h\cdot\beta\|}.
$$
Both nonconstant summands are bounded by $C W(1/(P\|h\cdot\beta\|))$. For each $h$, summing over permitted scales costs $O(W(1/(R(h)\|h\cdot\beta\|)))$ by geometric decay in each scale (at most $t$ choices for the location of a remainder). This proves (1).

Truncate the Halton box endpoints to $\lceil\log_{b_i} X\rceil$ digits. At most one sample per coordinate falls in each discarded elementary interval, and the total expected volume error times $N\le X$ is bounded. Expand the truncated intervals into elementary base intervals. Every product selects a single residue class modulo $B=\prod b_i^{u_i}$ by digit reflection and the Chinese remainder theorem, with bounded multiplicity per $B$ and $0\le u_i\ll L$. For that class apply (1) with $\beta=B\alpha$ and the appropriate translation. The residue count differs from $N/B$ by at most one. Hence
$$
 \max_{N\le X}ND_N^*\ll L^d+\sum_{B,h} W(1/(R(h)\|Bh\cdot\alpha\|)), \tag{3}
$$
where $B,h$ range as above.

## 2. Metric estimates

For each dyadic $q>0$ count the events
$$
 \|Bh\cdot\alpha\|<\delta_h,\qquad \delta_h=\min(1/2,1/(q R(h))).
$$
Write $Z_q$ for their number and $\mu_q=\mathbf EZ_q\ll L^d/q$. Endpoints are null sets throughout. Write $h=av$ up to an overall sign, where $v$ is a primitive integer vector (signs normalized by taking the first nonzero entry positive) and $a>0$, suppressing the duplication by signs in (3). Set $n=Ba$, $x=v\cdot\alpha\bmod1$. An event consists of arcs centered at $j/n$ of radius $\delta_h/n$. Let $Z_q(D)$ keep only arcs with $\gcd(j,n)\le D$ for $D\ge1$.

We show with fixed $C$ that
$$
 \mu_q-\mathbf E Z_q(D)\ll L^d/(q\sqrt D),\qquad
 \operatorname{Var} Z_q(D)\ll
 \frac{L^d}{q}(1+\log D)^C+\frac{L^{2d}}{q^2\sqrt D}. \tag{4}
$$
For given $v$ with $r$ nonzero coordinates, $R(h)=R(v)a^r$. Summing first over $a\le CX$, the proportion lost among the $n$ centers is at most $\sum_{e\mid Ba,\ e>D}1/e$. Thus the weighted sum of these proportions with weights $a^{-r}$ is at most
$$
 C L^{1_{r=1}}\sum_{e>D}\frac{\gcd(e,B)}{e^2}\ll L^{1_{r=1}}D^{-1/2}.
$$
Indeed $a$ must be a multiple of $e/\gcd(e,B)$ and $\sum_e\gcd(e,B)e^{-3/2}\ll1$ uniformly by summing first over divisors of $B$, supported on a fixed set of primes. Sum over $O(L^s)$ choices of $B$ and use $\sum_v R(v)^{-1}\ll L^r$ for fixed support, or $O(1)$ for $r=1$ by primitivity. This proves the first assertion.

Distinct primitive directions give independent pairs of events by Haar measure. For the same $v$, consider two systems with denominators $n,n'$ and respective widths $\delta,\delta'$. The total intersection from pairs of **unequal** centers is at most $(2\delta)(2\delta')$ even before thinning. Indeed the overlap function of two arcs as a function of their center difference is nonincreasing with circular distance on $[0,1/2]$ (for combined lengths above one pass to complements). The differences of centers form a uniform grid of size $\operatorname{lcm}(n,n')$, each point repeated $\gcd(n,n')$ times. The grid sum excluding zero is at most the grid size times the integral, by integrating towards zero over a mesh interval for every positive and negative grid point separately, counting the antipode at most once. The integral is the product of arc lengths. This proves the assertion. Consequently, apart from equal centers the second moment costs at most $\mu_q^2$, which after subtracting the squared trimmed mean leaves at most the last term of (4).

Write $n=ju,n'=ku$ with $j,k$ coprime. A common center has numerator divisible by $j$ in the first system and $k$ in the second, forcing $j,k\le D$. Their total intersection is bounded by
$$
 \frac{2}{qR(v)}\min\left(\frac{B^r}{j^{r+1}u^r},\frac{(B')^r}{k^{r+1}u^r}\right).
$$
Here $u$ is a multiple of
$$
 U=\operatorname{lcm}(B/\gcd(B,j), B'/\gcd(B',k)).
$$
Since $B/(jU), B'/(kU)\le1$, summing over these multiples and using the geometric mean bounds the sum, apart from $2/(qR(v))$, by
$$
 C L^{1_{r=1}}\frac{\sqrt{BB'}}{jkU}
 \le C L^{1_{r=1}}\frac{\gcd(B,B')}{\sqrt{BB'}}
    \frac{\gcd(B,j)}j\frac{\gcd(B',k)}k.
$$
Now $\sum_{j\le D}\gcd(B,j)/j\ll(1+\log D)^C$ by summing over the divisors of $B$ at most $D$, and
$$
 \sum_{B,B'}\gcd(B,B')/\sqrt{BB'}\ll L^s
$$
by geometric decay in every difference of base exponents. Summing over $v$ as before proves (4).

## 3. Convergence

Put $L=2^m$, $A=L^d\min(\psi(m-1),m^2)$. In the convergence case $\sum_m L^d/A<\infty$ and $mL^d=o(A)$ by monotonicity. Outside probability $O(L^d/A)$ there are no events at any dyadic level $q>A$, and none have been removed at any $q\le A$ with $D=(A/q)^4$, by the first moment and (4). On this event the sum in (3) is bounded by
$$
 C\sum_{q\le A} W(q) Z_q((A/q)^4),
$$
using dyadic $q$ down to zero. This last sum has mean $O(L^d(1+\log A))=o(A)$. Its standard deviation is by (4) and the triangle inequality at most
$$
 C\sum_{q\le A}q\left[\sqrt{L^d/q}(1+\log(A/q))^C+
 \frac{L^d}{q}\frac qA\right]\ll\sqrt{AL^d}+L^d.
$$
Chebyshev and Borel–Cantelli give an almost sure $o(A)$ bound, by taking a countable sequence of positive error ratios tending to zero. For $2^{L/2}<N\le2^L$ the denominator in the theorem dominates a constant multiple of $A$, proving convergence.

## 4. Divergence

Fix a large integer $C_0$ depending only on the bases and dimensions, and any fixed integer $K\ge1$. Again $L=2^m$. Retain shells with $\psi(m+C_0)\le L^2$. The deleted reciprocal sum is finite. In a retained shell take all
$$
 B=\prod b_i^{u_i},\quad L\le u_i\le 3L/2,\qquad
 2^L\le h_j\le 2^{3L/2}\quad(1\le j\le t).
$$
For $t\ge2$ require $h$ primitive. For $t=1$ require $h$ coprime to all bases. Put
$$
 \eta_h=1/(K L^d\psi(m+C_0)R(h)).
$$
We claim that almost surely $\|Bh\cdot\alpha\|<\eta_h$ infinitely often.

For $t\ge2$, the expected event count per retained shell is $\asymp 1/(K\psi(m+C_0))$. Indeed $\sum_h R(h)^{-1}\asymp L^t$ even with primitivity. To see the lower estimate, remove multiples of each integer $j\ge2$ from all coordinates by the union bound. For fixed $j$ the relative weight tends to $j^{-t}$, uniformly dominated by $Cj^{-t}$ by the harmonic sum over multiples. Their limiting sum is $\zeta(t)-1<1$. Distinct primitive vectors have independent events in pairs, and the same vector cannot recur across shells. For fixed $h$ the equal-center estimate from §2 bounds the covariance from above by $2\eta_h\gcd(B,B')/\max(B,B')$. Thus the variance through any number of shells is bounded by a constant times the expected count by the geometric estimate in §2. Chebyshev on a subsequence of diverging expectations gives the claim.

For $t=1$ the integers $n=Bh$ are distinct, since the base primes in $n$ determine $B$. Apply the classical Duffin–Schaeffer theorem of 1941 in its original positive-ratio case, with radii $\eta_h$ in $\|n\alpha\|$ and zero otherwise. The sum of radii diverges since $\sum_h 1/h\asymp L$ and there are $\asymp L^s$ bases per shell. Weighting by $\varphi(n)/n$ retains a fixed positive proportion along completed shells. Indeed $\varphi(B)/B$ is a fixed positive constant, and $\sum_h\varphi(h)/h^2\gg L$ under the coprimality restriction. For the latter use $\varphi(h)/h=\sum_{a\mid h}\mu(a)/a$ and harmonic summation over integers coprime to the fixed base primes, giving a positive constant times $L$ by the absolutely convergent Euler product. This proves the claim without requiring the unrestricted Duffin–Schaeffer theorem.

For any such success let $M=\lfloor 1/(8\eta_h)\rfloor$ and $N=BM$. The product of intervals $[0,b_i^{-u_i})$ in the Halton coordinates selects exactly $n$ divisible by $B$. Test it times the exponential $e^{2\pi i h\cdot x}$ in the last coordinates. Its integral is zero and its sample sum has real part $\gg M$ by the resonance. The sum has absolute value $O_t(R(h)ND_N^*)$, by expanding each exponential as its endpoint value minus the integral of its derivative against an anchored interval indicator. Hence $ND_N^*\gg K L^d\psi(m+C_0)$. For all sufficiently large $m$ we have $\log N\le 2^{C_0} L$, by the shell restrictions and the original choice of $C_0$ large enough, independently of fixed $K$. Thus the limsup is at least a constant times $K$. Intersect over integer $K$ to finish.

## 5. A finite corollary

For sufficiently large primes $p$ coprime to all bases and at least half the generators $g\in\{1,\ldots,p-1\}^t$, the hybrid point set
$$
 (n/p,\phi_{b_1}(n),\ldots,\phi_{b_s}(n),\{ng/p\}),\qquad 0\le n<p,
$$
has
$$
 pD_p^*\ll (\log p)^d\log\log p.
$$
An [extension to all large sample sizes](supporting/hybrid/composite.md) gives the same order for a positive proportion of unrestricted generators. The prime result gives the almost-logarithmic saving asked for in [Larcher's Open Problem 9](https://arxiv.org/abs/1407.2380).

Take first $g$ uniform in $\mathbb F_p^t$, and let $X=2^L$ be the least power of two at least $p$. The first coordinate selects a prefix with rounding cost at most one. Apply §1 with $\alpha=g/p$, separating the nonzero frequencies with $Bh\cdot g=0\pmod p$ before (1). For each product of scales of volume parameter $P$, each such frequency costs $O(1+M/P)$, using (2) and the trivial $M$ bound in the smoothed sum. There are $O(P)$ candidate frequencies. Each has probability $1/p$ of resonance unless $h=0\pmod p$, and these latter nonzero integer vectors number only $O(1)$ and occur only for $P\ge p/2$. Thus the expected cost is $O(1)$ per product, uniformly even taking the supremum over all $M\le p$, boxes and shifts. Across all $B$ and scales it is $O(L^d)$.

For the other frequencies the right side of (3) still applies with its corresponding restriction. Count only nonzero residues in $Z_q$. The elementary grid estimate $\mathbf P(0<\|Bh\cdot g/p\|<u)\le2u$ gives $\mathbf E Z_q\ll L^d/q$. There is no event above $q=L^{d+1}$ except with probability $O(1/L)$. Summing $W(q)\mathbf E Z_q$ up to that level costs $O(L^d\log L)$. Markov's inequality and restriction to generators with all entries nonzero give the asserted order for any fixed positive proportion below one, with a constant depending on that proportion.

The same bound holds for at least half the parameters $a\in\mathbb F_p^\times$ with generators $(a,a^2,\ldots,a^t)$. Indeed for $h\not\equiv0\pmod p$, the polynomial $B\sum_j h_j a^j$ is nonconstant and takes each prescribed value at most $t$ times. Thus all probability estimates in this section persist up to a constant.
