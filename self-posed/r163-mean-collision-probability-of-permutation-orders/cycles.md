# Weights of cycle lists with a large least common multiple

This is an auxiliary estimate for the [diagonal collision probability](PROOF.md). We sum over the square of sizes $I_X=[X,2X]\cap\mathbb Z$ as an upper bound for the sum along the diagonal. For each pair $(n,m)$ we sample independent uniform permutations of $n,m$ letters and consider the event that their orders are equal.

## Preparations

All logarithms are natural. For a list of cycle lengths $b_1,\ldots,b_j$ up to permutation, with multiplicities $a_r$, Cauchy's cycle formula gives probability
$$
 \frac1{b_1\cdots b_j\prod_r a_r!}
$$
in the symmetric group of size $\sum b_i$. Equivalently, one can sum over ordered lists with weight $1/(j!\prod b_i)$. Thus summing over **all** sizes up to $2X$ and removing the restriction on the sum of the lengths costs no further size factor. For lists split into long and short cycles, the weights of the two sublists multiply, with separate factorials. We include the empty list with weight one and least common multiple one.

Put $L=\lfloor\log X/\sqrt{\log\log X}\rfloor$, fix $0<\delta<1$, and call a length long if it exceeds $X^\delta$. There is a fixed $K=K(\delta)$ such that for every pair in the square, the part of $P(n,m)$ where either permutation has more than $L$ cycles or at least $K$ long cycles is $O(X^{-10})$.

Indeed, the probability of more than $30\log X$ cycles is $O(X^{-18})$ by Markov's inequality and $\mathbb E 2^{\#\text{cycles}}=n+1$ (insert each new letter as a singleton or after an earlier letter). Therefore, conditioning on the opposite permutation, we may assume its order $d$ has $\log d=O(\log^2 X)$. Every cycle length on the tested side must divide $d$. Uniformly for these $d$,
$$
 H(d)=\sum_{b\mid d} b^{-1}\le (\log\log X)^{O(1)},\qquad
 H_>(d)=\sum_{b\mid d,\ b>X^\delta} b^{-1}\le X^{-\delta/4+o(1)}.
$$
For the first bound, $\log H(d)\le O(1)+\sum_{p\mid d}1/p$. The primes above $Y=(\log X)^2$ contribute $O(1)$ as there are $O(Y)$ prime factors. For the others $\sum_{p\le Y}1/p\le e\log\zeta(1+1/\log Y)\le e\log(1+\log Y)$. For the second bound use $H_>(d)\le X^{-\delta/4}\prod_{p\mid d}(1-p^{-3/4})^{-1}$. The logarithm of the product is $O(\sum_{i\le O(Y)}i^{-3/4})=O(\sqrt{\log X})$, by ordering the primes. By the cycle formula the tested probabilities are bounded by
$$
 \sum_{j>L}\frac{H(d)^j}{j!}=O(X^{-20}),\qquad
 e^{H(d)}H_>(d)^K/K!=O(X^{-11})
$$
on taking $K>48/\delta$. This proves the claimed truncation, using both directions.

## Summing the probability weights

For a retained collision let $D_1,D_2$ be the least common multiples of the two long lists and $D=\operatorname{lcm}(D_1,D_2)$. In particular $D\le(2X)^{2K}$. For fixed $D$ there are at most $X^{o(1)}$ choices of the two long lists by the divisor bound $\tau(D)=D^{o(1)}$, with $K$ fixed. Their total weight is bounded as follows.

For $D>Z$ we bound the total probability over all pairs. Fix the two long lists. Their combined weight is at most $1/(D_1D_2)$. For each prime power $p^a\Vert D$ that does not divide $D_i$, one of the short cycles on side $i$ must have length divisible by $p^a$. Let $B_i$ be the product of those powers. Each such power is missing on at most one side, so that
$$
 \omega(B_1)+\omega(B_2)\le\omega(D),\qquad D_i B_i\ge D.
$$
Here $\omega$ counts distinct prime factors. With $j\le L$ ordered short cycles on side $i$, assign the required powers to their witnessing cycles in at most $L^{\omega(B_i)}$ ways. If a cycle receives powers with product $h$, the sum of its reciprocal weights is at most $H/h$, where $H=\sum_{b\le 2X}1/b$. This also applies to an empty assignment. Summing over the short lists on that side therefore costs at most
$$
 \frac{L^{\omega(B_i)}}{B_i}\sum_{j\le L}\frac{H^j}{j!}
 \le \frac{L^{\omega(B_i)}}{B_i}X^{o(1)},
$$
since $L\log(eH/L)=o(\log X)$. As a pair of full lists specifies its two sizes, the total retained collision probability over the square for $D>Z$ is at most
$$
 X^{o(1)}\sum_{D>Z}\frac{L^{\omega(D)}}{D^2}
 \le X^{o(1)}Z^{-1+\eta}\prod_p\left(1+\frac{L}{p^{1+\eta}-1}\right)
 \le X^{o(1)} Z^{-1+\eta}                                             \tag{2}
$$
for any fixed $0<\eta<1$, since the logarithm of the product is $O_\eta(L)$. The factor $X^{o(1)}$ counting long lists was extracted before extending the sum beyond $(2X)^{2K}$.

We also need the contribution of a single dyadic band $Z<D\le2Z$, where $Z$ is polynomial in $X$. Taking $\eta$ arbitrarily small shows that the bound there is $X^{o(1)}/Z$. Moreover a uniform gain on the long-list product bound $1/(D_1 D_2)$ in that band multiplies this last estimate by the same factor. All weights in the upper bound are nonnegative.
