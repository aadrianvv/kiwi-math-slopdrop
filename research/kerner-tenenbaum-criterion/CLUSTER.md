# The microscopic divisor-multiple process: a Poisson cluster law

Research draft, 14 December 2026. Companion to the [continued-fraction criterion](PROOF.md), pending independent review.

Write $q_j$ for successive convergent denominators of a fixed irrational $\theta$. Here assume
$$
\log\log q_{j+1}=o(\log q_j).
\tag{H}
$$
This includes all irrationals of finite Diophantine type and the full sufficient class in [Kerner–Tenenbaum (2004), Theorem 1.1](https://tenenb.perso.math.cnrs.fr/PPP/min%7C%7Ctheta_d%7C%7C.pdf#page=3). It is strictly stronger than the necessary and sufficient condition for the **logarithmic** normal order in the companion proof of [Tenenbaum's question (29)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=17). No necessity for (H) at the microscopic scale is asserted.

## Statement

For a uniform positive integer $n\le N$, put $\tau=\tau(n)$ and
$$
\Xi_n=\sum_{d\mid n}\delta_{\tau\|d\theta\|}.
$$
Here $\|\cdot\|$ denotes distance to the nearest integer. Let $V_p$ be independent with $\Pr(V_p\ge a)=p^{-a}$ for nonnegative integers $a$. Define
$$
R(V)=\prod_p\left(1-\frac{V_p}{(V_p+1)p}\right).
$$
This product is positive almost surely by $\sum_p\Pr(V_p\ge1)/p<\infty$.

**Theorem.** The limit of $\Xi_n$ in distribution is the following random locally finite point measure on $[0,\infty)$:

* Conditional on $V$, take Poisson parent points $y$ of intensity $2R(V)\,dy$.
* At **each parent independently**, draw independent indices $0\le J_p\le V_p$ with probabilities proportional to $\phi(p^j)/p^j$ for $j=0,\ldots,V_p$.
* Replace $y$ by the points $ly$ for all positive integers $l$ such that $v_p(l)\le V_p-J_p$ for every prime $p$. Include $l=1$.

In particular for each fixed $x\ge0$,
$$
\boxed{\displaystyle
\lim_{N\to\infty}\Pr\left(\tau(n)\min_{d\mid n}\|d\theta\|>x\right)
=\mathbb E \exp\{-2xR(V)\}.}
\tag{1}
$$
The clusters are necessary: e.g., when both $d$ and $2d$ divide $n$, a very small hit at $d$ forces a hit at $2d$. Local finiteness holds since only finitely many parents can affect a bounded interval, and almost surely each has positive location.

We prove convergence of the counts on finite collections of bounded disjoint intervals, with tight total counts on compact sets. These characterize the asserted point-process convergence. Use $X=\log N$, $t=\log X$, $b=\log 2$ throughout.

## 1. The cutoff, and hits we can ignore

Put $\gamma=1/20$, $G=\exp(X^\gamma)$, $Z=X^B$, where $B$ is a large constant, allowed later to grow sufficiently slowly. Call primes above $G$ giant. From (H) there exists $J=J(N)\to\infty$, $J\le t$, so slowly that
$$
\|h\theta\|>G^{-1/5}\qquad(1\le h\le X^J).
\tag{2}
$$
Indeed this first holds up to $X^A$ for every fixed $A$, by the best-approximation property and $\|q_j\theta\|\ge1/(q_j+q_{j+1})$ for the last denominator up to $X^A$; now diagonalize. It follows that for every fixed $D$ and $0<|h|\le X^{J/2}$ there is a reduced approximation
$$
|h\theta-u/q|\le q^{-2},\qquad X^D<q\le G^{1/4}.
\tag{3}
$$
Use the last convergent of $h\theta$ up to $G^{1/4}$ and exclude small $q$ by (2).

Fix $T>0$. With probability tending to one,
$$
n=c\prod_{i=1}^K p_i,\quad
c=\prod_{p\le Z}p^{v_p(n)}\le X^{J/4},\quad
\tau(c)\le e^{\sqrt t},\quad t/2\le K\le2t,
\tag{4}
$$
where $p_i>Z$ are distinct primes, at least $t/2$ of them giant. Indeed the expected logarithm of the small-prime part is $O(\log Z)$, its expected number of prime factors with multiplicity is $O(1+\log\log Z)$, and repeats above $Z$ cost $O(1/Z)$. The two prime counts follow by Mertens and Chebyshev (variance $O(t)$ from $\Pr(pq\mid n)\le1/(pq)$ for distinct primes and total first-moment floor error $O(\pi(N)/N)$). For any subset $S$ of the labels write $M_S=\prod_{i\in S}p_i$. Call $S$ eligible if it contains a giant and has size at least two.

**Reduction.** With probability tending to one, every point of $\Xi_n$ in $[0,T]$ comes from $d=aM_S$ with $a\mid c$ and $S$ eligible.

Indeed its unscaled distance is at most $\eta=X^{-b/3}$ by (4) for large $N$. The product of all prime powers in $n$ from primes at most $G$ has expected logarithm $O(\log G)$, hence is $\le\exp(X^{2\gamma})$ with high probability. A divisor without giants therefore lies in $O(X^{2\gamma})$ dyadic intervals. Use the first bound in (6) of the criterion proof and the identical convergent-tail deletion there: for dyadic $D\ge D_0$, discard integers $n$ divisible by any chosen denominator, costing at most a reciprocal tail tending to zero as $D_0\to\infty$. For the remaining divisors the hit probability is
$$
\ll X^{2\gamma}\eta +D_0^{-1/20}.
$$
Fixed smaller divisors eventually do not hit. This proves negligibility.

For a single giant the prospective divisor is $ap$ with $a\le X^{J/4}$ and $p>G$. Uniformly for these $a$ and $G/2\le D\le N$, we have
$$
\#\{D\le p<2D:\ \|a\theta p\|\le\eta\}
\ll \frac{t^2 D}{\log D}(\eta+D^{-1/20}).
\tag{5}
$$
Here and below $p$ denotes a prime. For clarity, repeat exactly the dyadic sieve giving (6) in §1 of the criterion proof, with $\theta$ replaced by $a\theta$, $z=D^{1/(20000t)}$, order $2\lceil 50t\rceil$, now using $\prod_{\ell\le z,\,\ell\nmid v}(1-1_{\ell\mid d})$ over primes $\ell$. The last denominator $v\le D^{4/5}$ of $a\theta$ is $>1$ by (2), so $v\nmid p$ automatically. Each prime in the interval gets weight one. The main density is now $\ll(v/\phi(v))/(1+\log z)\ll t^2/\log D$, plus the Bonferroni tail $\ll e^{-10t}$. The number and coefficient bounds on sieve terms are unchanged. The same $O(D^{91/100})$ error for large $v$ and $O(D^{1/100})$ per allowed residue and short interval for small $v$ are absorbed exactly as before, proving (5). Summing with divisibility probability $1/(ap)$ costs
$$
\ll (1+Jt)t^3(\eta+G^{-1/20})=o(1).
$$
This proves the reduction.

## 2. Product boxes and their weights

Partition the primes in $(Z,G]$ and $(G,N]$ into boxes of relative interval length between $t^{-4}$ and $3t^{-4}$, merging a short last piece. The prime number theorem with classical error gives, for each box with left endpoint $P$, cardinality $\gg Pt^{-4}/\log P$ uniformly: $\log P\ge Bt$.

For $c,K$ obeying (4) and ordered boxes $\mathcal B=(B_1,\ldots,B_K)$ with the required number of giant labels, use only boxes for which the product of the upper endpoints times $c$ is at most $N$. Give this environment weight
$$
w(c,K,\mathcal B)=\frac{\prod_i |B_i|}{K!\,N},
\tag{6}
$$
and sample the labels independently and uniformly from the indicated prime boxes. This subprobability model has mass $1-o(1)$ and agrees, up to $o(1)$ total variation, with (4) in a random order. Indeed a missed boundary product requires $n\ge N/(1+3t^{-4})^{2t}$; distinct labels are counted with exactly their correct mass, and including repeated labels costs $o(1)$ since their aggregate weight for each integer is at most $1/N$ and some $p^2\mid n$ with $p>Z$. Normalize when speaking of probabilities; even on repeated labels define the formal $\tau=2^K\tau(c)$ and keep all subsets.

The box weights are dominated by reciprocal prime sampling:
$$
w(c,K,\mathcal B)\le \frac{2}{cK!}\prod_i\sum_{p\in B_i}\frac1p .
\tag{7}
$$
Summing this majorant, even allowing all boxes and all $Z$-smooth $c$, costs at most
$$
2\prod_{p\le Z}(1-1/p)^{-1}\exp\left(\sum_{Z<p\le N}1/p\right)\ll X
\tag{8}
$$
for the range $K\le2t$. For a fixed ordinary/giant class vector, the normalized product sampling on the right of (7) takes independent boxes with masses proportional to their sums of reciprocal primes within the specified class. We use that auxiliary law **only to bound absolute errors**.

## 3. A simultaneous equidistribution estimate

Write $e(u)=\exp(2\pi i u)$. Fix $k,A>0$, $k$ an integer. Take $B$ sufficiently large in terms of $k,A$. Fix $K\le2t$, a class vector, and $j\le k$ distinct eligible subsets $S_1,\ldots,S_j$. For integer coefficients $|h_i|\le X^{J/2}$, not all zero, we claim
$$
\mathbb E_{\mathcal B}\left|
\mathbb E_{\rm labels\mid\mathcal B}
 e\left(\theta\sum_{i=1}^j h_i M_{S_i}\right)\right|\ll X^{-A}.
\tag{9}
$$
The outer average uses the auxiliary independent box law in §2; the coefficients may depend on $c,K$, the class vector and the subsets but not on the finer boxes. All bounds are uniform in these data.

Choose an inclusion-maximal $S$ among the terms with nonzero coefficient, and call its coefficient $h$. For every other nonzero term choose one coordinate in $S$ absent from that term. Collect these coordinates in $I$, adding a giant coordinate $i_0\in S$ and, if necessary, another coordinate of $S$ so $2\le r=|I|\le k+1$.

Conditional on the boxes, apply Cauchy–Schwarz differencing in all coordinates of $I$. The modulus of the inner expectation in (9), raised to $2^r$, is bounded by
$$
\mathbb E e\left(h\theta\, W\prod_{i\in I}(p_i-p_i')\right),
\qquad W=\prod_{i\in S\setminus I}p_i ,
\tag{10}
$$
using independent copies within each differenced box. In each step square after averaging over that coordinate and bound by the average of the square over all remaining variables. Every other active monomial is killed by at least one difference. In particular (10) is real nonnegative. Average it over all boxes **before** estimating the undifferenced product $W$, using Jensen on the left.

Condition on the boxes of $I$ with left endpoints $P_i$. Each difference has maximal atom $\ll X^2/P_i$ and size at most $2P_i$; any zero costs $O_k(X^{2-B})$. The remaining labels, already averaged over their boxes, are independent with single-prime masses $\ll 1/(tp)$ since both classes have reciprocal mass $\gg t$. Thus
$$
\Pr(W=m)\le X^{C_1}/m
$$
with an absolute $C_1$: for $l\le2t$ labels use at most $l!$ orders times $(C/t)^l/m$. This also covers the empty product.

On $D\le W<2D$ dyadic, put $u=p_{i_0}-p_{i_0}'$, $v=W\prod_{i\ne i_0,\ i\in I}(p_i-p_i')$, excluding zeros. Their independent subprobability weights $a_u,b_v$ are supported on $|u|\le U=2P_{i_0}$ and $|v|\le V=2D\prod_{i\ne i_0,\ i\in I}2P_i$. Here $U\ge G$, $V\ge X^B$. They satisfy
$$
\sum_u a_u^2\ll X^2/U,\qquad
|b_v|\ll_k X^{C_1+2r}\tau_r(|v|)/V,\qquad
\sum_v b_v^2\ll_k X^{C_k}/V
$$
for constants independent of $B$. For the middle bound count ordered factorizations into $r$ positive integers, allowing signs separately. For the last bound use $\tau_r(m)^2\le\tau_{r^2}(m)$: pairs of exponent lists of sum $a$ can be injected into nonnegative $r\times r$ arrays of sum $a$ by choosing one array with those margins. Also $\sum_{m\le V}\tau_l(m)\le V(1+\log V)^{l-1}$ by harmonic summation, and $\log V\ll_k X^2$.

Use (3) for $\alpha=h\theta$ with $D$ there replaced by $B$. Cauchy–Schwarz in $u$, summing its range over all integers, and then in each correlation of the $b_v$, gives
$$
\begin{aligned}
\left|\sum_{u,v}a_u b_v e(\alpha uv)\right|^2
&\ll \|a\|_2^2\|b\|_2^2
 \sum_{|d|\le 2V}\min(U,\|d\alpha\|^{-1})\\
&\ll_k X^{C_k+2}\left(
1/q+1/V+(\log(2q))/U+q\log(2q)/(UV)\right).
\end{aligned}
$$
Indeed within each block of $\lfloor q/2\rfloor$ consecutive $d$ the phases are $1/(2q)$-separated by (3), giving $O(U+q\log(2q))$ per block. The bracket is $O(X^{-B})$ for fixed $B$ by $X^B<q\le G^{1/4}$. There are $O(X^2)$ dyadic ranges for $W$. Choosing $B$ sufficiently large absorbs these ranges, the zero differences and the $2^r$ root, proving (9).

## 4. Reduced parents and their mixed factorial moments

For $a\mid c$ and $z\in\mathbb R/\mathbb Z$, call $a$ a parent at $z$ in $I\subset[0,T]$ if $\tau\|az\|\in I$ and the nearest integer to $az$ is coprime to $a$ (well-defined modulo $a$). Denote the indicator by $E_{a,I}(z)$. For large $N$ a hit has unique nearest integer. The exact identity
$$
E_{a,I}(z)=\sum_{d\mid a}\mu(d)\,
  1_{\{\tau d\,\|(a/d)z\|\in I\}}
\tag{11}
$$
uses the Möbius function: on the right the scaled test detects exactly that the nearest numerator is divisible by $d$ and the original test holds. For uniform $z$ this has mean $2|I|\phi(a)/(a\tau)$.

Two different denominators $a,a'$ have joint parent probability $O(T^2/\tau^2)$ under uniform $z$. Indeed the reduced centers modulo one are distinct. Writing $g=(a,a')$, all differences of unreduced centers are multiples of $g/(aa')$, each with multiplicity $g$. At most $2(T/\tau)(a+a')$ pairs have **nonzero** circular difference at most $(T/\tau)(1/a+1/a')$; their overlaps have length at most $2T/(\tau\max(a,a'))$. Consequently if $A(z)$ counts parents in $[0,T]$ then
$$
\mathbb E A(z)\le 2T\,2^{-K},\qquad
\mathbb E \binom{A(z)}2\ll T^2\,2^{-2K}.
\tag{12}
$$

We detail the comparison needed to use these uniform calculations at the actual $z_S=\theta M_S$ for distinct eligible $S$. Fix $k$. In products of at most $k+1$ tests (11) at at most $k$ distinct such subsets, replace the $z_S$ by independent uniform points, **using the same point whenever a subset repeats**. The total error after weighting by (6) and summing over all ordered choices of subsets and core divisors is $o(1)$, for $B$ sufficiently large depending only on $k$. The same applies to restrictions of the choices depending only on $c,K$, class vector, and subsets.

Here are details establishing the claimed precision. Expand (11), and approximate each ordinary interval test on its underlying phase $(a/d)z$ by a trigonometric polynomial of degree $H=\lceil X^{100(k+1)}\rceil$. The target on that circle is a union of at most two intervals. Convolve its $H^{-1/2}$ enlargement with the Fejér kernel of order $H$ and add $C H^{-1/2}$ for an upper polynomial; use erosion and subtraction for a lower polynomial. The kernel has mass $O(H^{-1/2})$ outside this neighborhood of zero by its squared-sine formula. Thus the polynomials sandwich the indicator, have uniformly bounded coefficients and norms, and the integral of their nonnegative difference is $O(H^{-1/2})$. For products, the error from replacing each indicator by the upper polynomial is bounded by $O_k(1)$ times the sum of the upper-minus-lower polynomials. Their individual means in the independent uniform model are unchanged by any positive integer frequency multiplier.

In a product expansion the constant contributions are exactly the independent uniform integrals: combine frequencies **within** each subset first. All nonzero vectors of combined frequencies, including the single-factor error terms, have entries at most $(k+1)Hc\le X^{J/2}$ for large $N$. Use (9) with $A=500(k+1)^2$ and (7)–(8); there are $O_k(H^{k+1})$ Fourier terms per product. For fixed $c,K$ and class vector there are at most $O_k(X^{6(k+1)})$ choices of subsets, denominators, and Möbius divisors combined, using $2^K\le X^2$ and $\tau(c)\le X$. The bounds apply before summing the probabilities of the class vectors, which sum to one under the full reciprocal sampling for each $K$. Hence the total error is
$$
\ll_k X^{1+6(k+1)}
 \left(H^{-1/2}+H^{k+1} X^{-500(k+1)^2}\right)=o(1).
$$
This comparison avoids paying a Fourier cost proportional to $c$.

For a fixed integer $Q\ge1$ mark a parent by the finite set
$$
F_Q(a)=\{1\le l\le Q:\ l\mid c/a\}.
$$
Use finitely many disjoint cells $(I_\nu,F_\nu)$ of positions in $[0,T]$ and mark values. At each eligible subset keep only the parent of smallest denominator in $[0,T]$, if any. The chance of any discarded parent is $o(1)$ by the comparison and (12), summing over at most $2^K$ subsets. Let $Y_\nu$ count retained parents in each cell.

In the mixed falling-factorial moment of total order $k$, sum over ordered distinct eligible subsets (each has at most one retained cell). One may replace each selected-cell indicator by its full parent count in that cell. Indeed the resulting nonnegative product error is at most a sum over the $k$ positions of twice $\binom{A}2$ at that position times the product of total parent counts at the others. By the comparison and (12), the summed error is $o(1)+O_{k,T}(\mathbb E 2^{-K})=o(1)$. The comparison for the full counts now gives independent uniform integrals. The number of eligible subsets is $2^K(1+o(1))$ uniformly by the giant count in (4). Thus for nonnegative $k_\nu$ of sum $k$, with $(u)_j$ the falling factorial,
$$
\mathbb E\prod_\nu(Y_\nu)_{k_\nu}
=\mathbb E\prod_\nu
\left(
\frac{2|I_\nu|}{\tau(c)}
 \sum_{\substack{a\mid c\\F_Q(a)=F_\nu}}
 \frac{\phi(a)}a
\right)^{k_\nu}+o(1).
\tag{13}
$$

For a single choice of cutoffs valid for every fixed moment, let $B=B(N)$ increase to infinity sufficiently slowly by diagonalization. More explicitly, on stage $m$ take a constant $B_m\ge m$ large enough for the estimates through order $m$. Choose the start of that stage sufficiently large to make the errors in (4), the reduction for $T=m$, the box comparison, and the absolute error bounds through order $m$ above at most $1/m$ (and $B_m\le \sqrt{J}$). All were proved for each such fixed constant, uniformly in interval endpoints in $[0,m]$ and restrictions by marks. This also keeps the core in (4) and the auxiliary reciprocal masses in §3 in the stated ranges. No convergence of unbounded moments is inferred merely from total variation: (13) is proved in the normalized box model; total variation is used for bounded functions and events.

## 5. Limit and reconstruction

For the empty mark restriction, the mass factor in (13) without $2|I_\nu|$ is
$$
\frac1{\tau(c)}\sum_{a\mid c}\frac{\phi(a)}a
=\prod_{p\mid c}\left(1-\frac{v_p(c)}{(v_p(c)+1)p}\right).
$$
With a mark restriction it is this product times the probability of the requested mark under independent exponents $J_p$ with the weights in the statement and $V_p=v_p(c)$; the mark uses only $p\le Q$. Under the actual distribution of $n$ the valuations at finitely many primes converge jointly to the independent $V_p$ by the Chinese remainder theorem. The expected effect on the product of primes above any cutoff $L$ is bounded by $\sum_{p>L}p^{-2}$, uniformly, since $\Pr(p\mid n)\le1/p$. The same bounded limiting calculations apply in the box model by total variation.

The right side of (13) therefore converges to the mixed factorial moments of conditionally independent Poisson counts whose means are
$$
2R(V)|I_\nu|\Pr\big(\{1\le l\le Q:\ v_p(l)\le V_p-J_p\ \forall p\}=F_\nu\ \big|\ V\big).
$$
They determine the joint distribution: the means are bounded and hence the generating functions of the limiting counts exist even at positive exponential arguments. Ordinary joint moment convergence follows from factorial moment convergence. This proves the asserted marked parent limit for fixed $Q$.

Finally, suppose $d=a'M_S$ hits, with nearest numerator $h'$ to $a'z_S$. Divide $h',a'$ by their gcd $l$ to obtain a parent of denominator $a=a'/l$ and position $y=\tau\|a z_S\|$. The original position is $ly$ with $l\mid c/a$. Conversely, each such parent and each $l\mid c/a$ with $ly\le T$ gives precisely the corresponding hit, since scaling the nearest numerator by $l$ still leaves distance at most $T/\tau<1/2$. Reduction recovers this parent and multiplier uniquely.

Ignore parents below $\varepsilon>0$. Now $Q=\lceil T/\varepsilon\rceil$ suffices to reconstruct all remaining points up to $T$, and counts in any finite family of intervals follow from finitely many marked parent cells by subdividing at the scaled endpoints. Limit endpoints have zero probability of an atom. The probability of any ignored parent has limsup at most $2\varepsilon$ by (13) at order one and the negligible multiple-parent error; the same bound holds in the limit. Letting $\varepsilon\downarrow0$ and using §1 and the box transfer proves the point-process statement. Since every parent contributes itself and no smaller point, (1) follows.

