# The digital versions of the typical discrepancy bound

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r096.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

This companion to [the rank-one lattice proof](supporting/larcher/PROOF.md) addresses [Larcher (2014), Open Problems 2 and 3](https://arxiv.org/abs/1407.2380), interpreted as finite-net questions with $N=q^m$ as $m\to\infty$. Let $q$ be a fixed prime and $d\ge2$ fixed. For a proportion tending to one of the parameters in **each** model below, the normalized star discrepancy satisfies
$$
 ND^*\gg_{q,d}m^{d-1}\log m .
$$

1. Use independent uniform $m\times m$ matrices $C_j$ over $\mathbb F_q$. For each column $n\in\mathbb F_q^m$ the digits of coordinate $j$ are $C_j n$, followed by zeros.
2. Fix any monic polynomial $f\in\mathbb F_q[T]$ of degree $m$ and choose $g_1,\ldots,g_d$ independently uniformly among units modulo $f$. For each polynomial $n$ of degree below $m$, the digits of coordinate $j$ are the negative-power coefficients of $ng_j/f$, read in order starting at $T^{-1}$. The result holds uniformly in $f$, also with $g_1=1$ by rescaling $n$. One may alternatively truncate after $m$ digits.

The [uniform matrix estimate](p15a-random-digital-nets.md) also handles every $m\ge2$ and every confidence parameter simultaneously. Ordinary box discrepancy dominates star discrepancy. For Problem 2 we use the finite-net interpretation because a fixed matrix size has just one sample size $N=q^m$. For Problem 3 the bound here is asymptotic in $m$ for each fixed $d,q$ and fixed confidence level. See the [literature notes](supporting/larcher/sources.md) for scope and priority checks.

Use terminating expansions at ambiguous points. In model 2 work first with truncation and transfer to the untruncated points by displacement. The literal dimension-one analogue fails in model 1 since an invertible matrix occurs with probability bounded away from zero and gives a regular grid. It likewise fails in model 2 with truncation.

## Prior work and scope

In [Larcher, p. 7](https://arxiv.org/pdf/1407.2380#page=7), Theorem 2.9 is an existence **upper** bound and Problem 3 asks for an average-type **lower** bound. The polynomial-lattice statement here concerns every monic modulus at each degree and unit generators over a prime field, with probability tending to one. It is not a claim of uniformity in arbitrarily small confidence parameters as in the [matrix result](p15a-random-digital-nets.md), nor an extension to all prime powers.

[Niederreiter, Theorems 1 and 4](https://dml.cz/bitstream/handle/10338.dmlcz/128322/CzechMathJ_42-1992-1_17.pdf#page=5) already relate discrepancy to the minimal relation size. [Kritzer and Pillichshammer, (1.1) and Theorem 1.1](https://www.dmg.tuwien.ac.at/nfn/PolyR.pdf#page=3) bound a quality parameter from below that enters a discrepancy **upper** bound. The metrical Walsh approach has a precedent in [Larcher and Pillichshammer, Theorem 2 for digital Kronecker sequences](https://arxiv.org/pdf/1302.5267#page=4), concerning infinitely many prefixes of an infinite sequence. The present proof accumulates separated resonances on many scales at the fixed size $N=q^m$. The [real-lattice companion](supporting/larcher/PROOF.md) supplies the pair-counting method, not a separate priority claim.

## 1. Adding resonant Walsh functions

For a nonzero polynomial $k$ of height $h=1+\deg k$ put
$$
 W_k(x)=\exp\left(\frac{2\pi i}q\sum_{a=1}^h k_{a-1}x_a\right),
$$
using polynomial coefficients and base-$q$ digits. Call a vector $k$ resonant if $\prod_j W_{k_j}(x_j)=1$ on every sample point, using truncated points. Assume all entries nonzero. We use only frequencies for which each coordinate projection is uniform on the first $h_j+b$ digits, where $h_j$ is that coordinate's height and $b$ is fixed with $q^{-b}\le 1/(16d)$. For any collection of resonances with pairwise height gaps at least $G=G(d,q)$ in **every** coordinate,
$$
 D^*\gg_{q,d}\sum_k q^{-\sum_j h_j}. \tag{1}
$$

To prove this choose $\epsilon=q^{-b}$ and let $\tau(u)=\min(u,1-u,\epsilon)$ on $[0,1]$. Each coordinate has $\tau(\{q^{h_j}x_j\})=\epsilon$ except on a fraction at most $4\epsilon$ of the sample, by uniformity of the next $b$ digits. Put
$$
 g_k(x)=W_k(x)\tau(\{q^h x\}),\qquad r_k=-q^{-h}g_k'(x).
$$
The continuous piecewise linear function $g_k$ vanishes at cell boundaries. Thus $|r_k|\le1$, and $r_k$ has mean zero on every cell of length $q^{-h}$. Also $r_k$ is constant on cells of length $q^{-h-b}$.

To test the normalized anchored discrepancy function, form the product over selected vectors of
$$
 1+\operatorname{Re}\prod_{j=1}^d r_{k_j}(x_j).
$$
For $G>b$, in every nonempty product of chosen functions or their conjugates the lesser-height factors in a coordinate are constant on the cells of the largest. Thus the product in that coordinate has mean zero, and its integral from any point to one has magnitude bounded by $q^{-h_{\max}}$. This proves that the nonnegative product has integral one. Use the product **minus one** as the test, of $L^1$ norm at most two, to discard the constant term. By integrating from each sample coordinate to one, a singleton contributes at least $(1-4d\epsilon)\epsilon^d q^{-\sum h_j}$, by resonance and the union bound. The uniform volume term vanishes since $\int g_k=0$ by Walsh cancellation. Every other subset contributes in modulus at most $2q^{-\sum_j\max h_j}$ by the same integration including the volume term. Order by first height. For first and last indices $i,i+l$ the cost is at most $2q^{-Gl}$ times the weight $q^{-\sum h_j}$ at $i$, and there are $2^{l-1}$ subsets. Taking $G$ sufficiently large proves (1).

## 2. Random matrices

Use height vectors with $m/(2d)\le h_j\le 3m/(2d)$ and total height $H$ between the limits
$$
 q^m m^{1/4-(d-1)}\le q^H\le q^m m^{1/3-(d-1)}. \tag{2}
$$
In each box take one vector per scalar line. There are $\asymp_{q,d}q^H$ per box. Resonance means $\sum C_j^t k_j=0$ on coefficient columns padded by zeros. It has probability $q^{-m}$, with pairwise independence for distinct lines. Moreover with probability tending to one the first $\lfloor 3m/(2d)\rfloor+b$ rows of every matrix have full row rank, by the union bound over nonzero linear combinations, giving the required coordinate uniformity.

Now apply exactly the layer count of §3 of the companion proof with logarithms to base $q$. There are $\asymp m^{d-1}$ boxes per layer and $O(m^{d-2})$ after prescribing one height. The mean per layer is $\asymp m^{d-1} q^{H-m}$, and variance at most the mean. With probability tending to one every layer has at least half the mean, and no resonant pair has a height gap below $G$ in any coordinate, since the total expected number of conflicts is $O(m^{-1/3}(\log m)^2)$. Equation (1) now gives the claim.

## 3. Polynomial lattices in at least three dimensions

The first $m$ digits of each coordinate run through all digit strings once, by invertibility of $g_j$ and triangularity of Laurent division. Consequently displacement by at most $q^{-m}$ in each coordinate on passing from truncated to full series changes $D^*$ by at most $2d q^{-m}$, even if a possible endpoint 1 is identified with 0 (at most one such point per coordinate). Resonance is equivalent to $\sum k_jg_j=0\pmod f$, since the negative first coefficient of $n\sum k_jg_j/f$ must vanish for every $n$ of degree below $m$.

Apply §§2–3 of the companion proof over $\mathbb F_q[T]$ with $N=q^m$, $L=m$, and size $|k|=q^{\deg k}$. Here are details of the substitutions.

* Use boxes of exact coordinate heights $h_j$, balanced within $\delta m/2$ of $m/d$, with totals (2). Each side has $(q-1)q^{h_j-1}$ elements. Use primitive polynomial vectors with first entry monic, so proportional vectors coincide. This normalization discards a constant fraction only and is included in the box volume. Require the same gcd bound with $f$ and exclude the same short triple relations in polynomial size. The volume and relation estimates are unchanged up to constants.
* Use monic divisors and monic irreducibles. For irreducible $p$ replace every prime size in the probability formulas by $|p|$, by the same local diagonalization. Identity (4) there holds unchanged with these sizes. Divisors of $f$ number $q^{o(m)}$ uniformly. For degrees at most a fixed $A$ the contribution is polynomial in $m$, and larger irreducibles contribute at most $2^{m/A}$. The sieve up to size $\sqrt m$ has product of degree $O_q(\sqrt m)$ since the number of degree-$i$ monic irreducibles is at most $q^i/i$. Residue counts in each side are exact for moduli of degree below $h_j$ even with leading coefficient fixed. Larger prime tails cost $O(\sum_{q^i>\sqrt m} q^{i(1-d)})$. Thus (2) of the companion has density $\prod_p(1-|p|^{-d})$ and the same error.
* In the large divisor bounds, a prescribed residue modulo $h$ in a side of scale $Y$ occurs $O_q(1+Y/|h|)$ times. The cross product argument uses divisibility by $h$ and the very same size bounds. Hence (3) and the layer argument there hold, including failure probability $O_{q,d}(m^{-1/5})$. The probability of unit coordinates before conditioning is $\gg_{q,d}(\log m)^{-d}$. Indeed the negative log per coordinate is $\sum_{p\mid f}|p|^{-1}+O_q(1)\le\sum_{i\le\log_q m}1/i+O_q(1)$ by separating larger degrees.

Conditioning on units and applying (1) proves the result.

## 4. Polynomial lattices in dimension two

Take $g_1=1$, $g_2=g$. First sample $g$ uniformly among all residue classes. The first $m$ Laurent digits of $g/f$ are independent uniform digits. Couple them to the initial digits of a uniform infinite Laurent fraction $z$. Its continued fraction partial quotient polynomials $A_i$ have independent degrees $D_i$ with
$$
 \Pr(D_i=r)=(q-1)q^{-r}\quad(r\ge1).
$$
Indeed the inverse branch $w\mapsto1/(A+w)$ for $\deg A=r$ maps the ball of negative-power series bijectively to the ball about $1/A$ of radius $q^{-2r-1}$, scaling all distances by $q^{-2r}$. Thus its probability is $q^{-2r}$ and the new remainder is again uniform. There are $(q-1)q^r$ choices of $A$.

For $J=\lfloor c_q m\rfloor$ with small fixed $c_q>0$, except with probability $O_q(1/m)$ their first $J$ degrees sum to at most $m/4$ by Chebyshev. These partial quotients agree for $g/f$ because the iterated inverse branch is a ball fixing twice the sum of degrees in initial digits. For every $2b+2\le r\le\tfrac12\log_q m$ the number of these degrees equal to $r$ is at least half its mean, except with total probability $O_q(m^{-1/2}\log m)$ by Chebyshev. Both properties survive conditioning on $g$ a unit by the unit probability above.

Write $P_i/Q_i$ for the convergents, starting at $0/1$. For each such degree $r=D_{i+1}$ take the resonant vector
$$
 (fP_i-gQ_i,Q_i).
$$
If $s_i=\sum_{j\le i}D_j$, its degrees are $m-s_{i+1}$ and $s_i$. Indeed $\deg Q_i=s_i$ by recurrence and $|Q_i g/f-P_i|=q^{-s_{i+1}}$ by substituting the next complete quotient into the convergent formula and using the unit determinant. Both heights allow $b$ spare digits. They are strictly monotone in opposite directions, so partition indices by residue modulo $G$ and take the class with greatest total weight in (1). We obtain
$$
 ND^*\gg_q\sum_{i\ \mathrm{selected\ before\ thinning}}q^{D_{i+1}-2}\gg_q m\log m,
$$
as each degree in the displayed range contributes order at least $m$. This concludes the proof.
