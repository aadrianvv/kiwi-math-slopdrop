# The reciprocal mass of a fixed divisor pattern

Fix positive integers $T,D$. Write $D_y(a)=\#\{d\mid a:d\le y\}$, $Y=\log y$, and
$$
 A_{T,D}(y)=\sum_{P^+(a)\le y,\ \tau(a)=T,\ D_y(a)=D}\frac1a .
$$
For all sufficiently large $y$,
$$
 A_{T,D}(y)\asymp_T
 \sum_{\prod_i(1+f_i)=T}
 \int_{\substack{t\in[1,Y]^s\\
 \#\{c: c\cdot t\le Y\}=D}}
 \prod_{i=1}^s e^{-(f_i-1)t_i}\frac{dt_i}{t_i},
 \qquad
 A_{T,D}(y)\ll_T (1+\log Y)^{\nu_2(D)} .
$$
The sum runs over unordered patterns of positive exponents $f_1,\ldots,f_s$. The vectors c range over integers $0\le c_i\le f_i$. Empty products and the zero-dimensional integral have their usual conventions. We may label prime positions at a bounded multiplicity cost.

## Comparing sums and integrals

Fix a pattern and the exact set of included vectors. Each nonempty cell arising from either primes or the integral has a strict point $v\in(0,1)^s$ in normalized coordinates. Indeed shrink the given positive coordinates divided by Y slightly toward zero. This preserves all strict exclusions and makes every included inequality strict. Choose one such v per cell, independently of Y.

Partition the nonnegative orthant into unit cubes indexed by their integer lower corners m. For each cube meeting the cell under consideration, choose one admissible point t in it. Move t to
$$
 t'=(1-C/Y)t+C v .
$$
Here C is a sufficiently large constant depending only on the finite list of cells, and $Y>2C$. Every coordinate moves by at most C. All normalized constraints after rescaling to the original units now have slack at least C times the corresponding strict slack at v. Thus the entire unit cube containing $t'$ lies inside the same cell in $[1,Y]^s$, with each coordinate above any prescribed fixed threshold. Any resulting cube receives only $O_T(1)$ original cubes by bounded displacement.

Put $B(m)=\prod_i e^{-(f_i-1)m_i}/(1+m_i)$. On the original cube both the integral mass restricted to $[1,Y]^s$ and the reciprocal prime mass with $t_i=\log p_i$ are $O_T(B(m))$, by the prime number theorem or a prime counting upper bound. On the resulting cube each mass is $\gg_T B(m)$ since bounded shifts preserve B up to constants. For the prime lower bound choose the fixed threshold high enough that every interval $[e^j,e^{j+1})$ there contains $\gg e^j/(1+j)$ primes and at least $2s$ primes. Distinctness therefore costs at most a constant factor even for repeated coordinate intervals. Mapping cubes occupied by either measure into full cubes for the other, then summing with bounded multiplicity, proves the comparison.

## The power of the iterated logarithm

Set $\nu=\nu_2(D)$ and order the primes occurring to exponent one as $p_1<\cdots<p_k$. Higher powers have bounded total reciprocal weight, and each singleton costs $O(1+\log Y)$ by Mertens. This suffices if $k\le\nu$. Otherwise write $p=p_{\nu+1}$ and $q=p_1\cdots p_{\nu+1}$. There must be a divisor
$$
 d\mid a/q,\qquad y/q<d\le y .
$$
Without one, each divisor of $a/q$ would contribute either all $2^{\nu+1}$ multiples by divisors of q to $D_y(a)$ or none.

If $q\ge\sqrt y$ then $p\ge y^{1/(2(\nu+1))}$, so all singletons from p on have bounded reciprocal mass. Otherwise $d>\sqrt y$ and some prime dividing d exceeds $y^\epsilon$ for $\epsilon=1/(2T)$ since $\Omega(a)<T$. If this prime occurs to exponent at least two in a, its reciprocal-power tail is $O(y^{-\epsilon})$, absorbing all logarithmic factors.

In the remaining case this prime is a singleton $P>p$. Fix the divisor vector for d and the position of P, with boundedly many choices. Holding the other primes fixed, $d=Pg$ gives $P\in(y/(qg),y/g]$, in addition to $P>y^\epsilon$. By Mertens' estimate with error $O(1/\log x)$, its reciprocal mass is
$$
 \ll_T (1+\log q)/Y\ll_T (\log p)/Y .
$$
On $2^{-j-1}<\log p/Y\le2^{-j}$ for $j\ge0$, p itself has bounded reciprocal mass, and each remaining singleton larger than p costs $O(1+j)$. The first $\nu$ singletons cost $O_T((1+\log Y)^\nu)$. Summing the additional factor $2^{-j}(1+j)^k$ proves the bound.
