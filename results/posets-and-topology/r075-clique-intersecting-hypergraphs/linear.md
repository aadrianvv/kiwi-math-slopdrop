# A measure with uniform nonzero block marginals

This lemma supplies the $k=t-1$ endpoint in [the main proof](PROOF.md). The argument works for general linear set systems. The degree bound $m^8$ is chosen for the interpolation there.

**Lemma.** Let $E$ be finite, and let $\mathcal C$ be a collection of $m$-element subsets of $E$ called blocks. Assume each coordinate belongs to at least one and at most $m^8$ blocks, and any two different blocks meet in at most one coordinate. For sufficiently large $m$ there is a probability law $\mu$ on $\{0,1\}^E$ with both properties below.

1. Its marginal on every block is uniform on the $2^m-1$ nonzero strings.
2. If $S$ is contained in no block, then $|\mathbb E_\mu\chi_S|\le 2^{-m}m^{-10}$.

Thus $g(S)=(2^m-1)\mathbb E_\mu\chi_S$ is the desired certificate. Its Fourier coefficient at $D$ is $(2^m-1)\mu(D)$, zero when $D$ misses a block. For nonempty $S$ in a block the sum of the character over nonzero strings is $-1$. In the main application the subsets of blocks are exactly the sets with $v(S)\le t$.

## Local estimates

Put $p=2^{-m}$. Write $O_*(p^a)$ for an absolute constant times a fixed power of $m$ times $p^a$, uniformly in $E$ and the collection. Consider the unnormalized weight
$$
W(y)=\prod_{i\in E}e^{\lambda_i y_i}
\prod_{C\in\mathcal C}\left(\mathbf 1_{y_C\ne0}e^{h_C(y_C)}\right),
\qquad
|\lambda_i|\le p^{3/4},\quad \|h_C\|_\infty\le p^{3/2}.
\tag{1}
$$
Weights obtained by deleting some factors and their corresponding hard constraints are also allowed in our estimates. We can work on any set of remaining coordinates supporting the retained factors. The all-ones assignment is always allowed.

For any set $R$ of at most $2m$ coordinates in such a law,
$$
\Pr(y_R=0)\le 2\cdot 2^{-|R|}.
\tag{2}
$$
Indeed, condition on all the other bits. If the zero assignment is allowed, every assignment on $R$ is allowed by monotonicity of the hard constraints. The log weights then differ by at most $2m(p^{3/4}+2m^8 p^{3/2})=o(1)$, proving (2).

The following elementary product estimate will be useful. Suppose at most polynomially many factors are of the form
$$
F_j=(1-I_j)e^{u_j}
$$
with $I_j$ zero-one indicators satisfying $\mathbb E I_j=O_*(p)$ and $\mathbb E I_j I_\ell=O_*(p^2)$ for distinct indices. Suppose also $|u_j|\le p^{3/4}$. No independence is assumed. Then
$$
\mathbb E\left|\prod_j F_j-1-\sum_j(F_j-1)\right|
=O_*(p^{3/2}).
\tag{3}
$$
Indeed all partial products are bounded by $2$. Telescoping the product, then telescoping each prefix minus one, bounds the error pointwise by $2\sum_{j<\ell}|F_j-1||F_\ell-1|$. Use $|F_j-1|\le I_j+2p^{3/4}$. When all $|u_j|\le p^{3/2}$ the same proof gives error $O_*(p^2)$ and $\mathbb E|F_j-1|=O_*(p)$.

## Prescribing the marginals

For $D$ either a singleton or a block, delete all factors whose coordinate sets meet $D$ and normalize the remaining product on the coordinates outside $D$. Given a fixed assignment $z$ on $D$, define $Z_D(z)$ as the expectation under this outside law of the product of the block factors meeting $D$ other than $D$ itself, evaluated with $y_D=z$. This is positive because the all-ones outside assignment satisfies every retained constraint and every block that meets but is not contained in $D$.

Each of the at most $m^9$ factors reintroduced in $Z_D$ depends on exactly one bit of $z$. Its hard constraint fails with probability $O_*(p)$ by (2), since all $m-1$ outside coordinates of that block must vanish. Two distinct such failures have joint probability $O_*(p^2)$ since the union of the outside sets has at least $2m-3$ coordinates. Hence the stronger version of (3) and $\log(1+x)=x+O(x^2)$ give
$$
\log Z_D(z)=\sum_{C\ne D:\, C\cap D\ne\varnothing}
\mathbb E_{\rm out}\big[\mathbf 1_{y_C\ne 0}e^{h_C(y_C)}-1\big]
+O_*(p^2).
\tag{4}
$$
The sum is affine in $z$ and is $O_*(p)$ in sup norm. In particular any non-affine dependence in (4) is small uniformly over all $2^{|D|}$ strings.

Let $\Pi_C$ be the uniform Walsh projection on the constant and singleton characters on block $C$. Its sup norm as an operator is at most $m+1$. The intended one-bit odds of $1$ to $0$ are $r=2^{m-1}/(2^{m-1}-1)$. Update the parameters simultaneously by
$$
\lambda'_i=\log r-\log\frac{Z_{\{i\}}(1)}{Z_{\{i\}}(0)},\qquad
h'_C=-(I-\Pi_C)\log Z_C .
$$
By (4), the new singleton parameters are $O_*(p)$ and the new block functions have sup norm $O_*(p^2)$. These obey (1) for sufficiently large $m$. The map is continuous on the finite-dimensional compact convex box in (1), so Brouwer's theorem supplies a fixed point.

Normalize $W$ at that point. Each coordinate has odds $r$ by the singleton update. On every block $C$ the marginal is supported on all nonzero strings, and its log density there equals, up to a constant,
$$
\sum_{i\in C}\lambda_i z_i+h_C(z)+\log Z_C(z).
$$
This is affine by the block update. Thus the log ratio of this marginal to the uniform law on nonzero strings is affine. The two distributions have the same coordinate means, so the two expectations of this log ratio are equal. Their difference is the sum of the two relative entropies, forcing equality of the distributions. This proves property 1.

## The remaining Fourier coefficients

Given $S$ contained in no block, choose $D\subseteq S$ of size at most three contained in no block. Indeed take any two coordinates of $S$. If a block contains them it is unique, and one can add a coordinate of $S$ outside that block. By the covering assumption $|S|\ge 2$.

Delete all factors meeting $D$ and use the normalized outside law as before, independently giving the bits in $D$ uniform values. Let $F$ be the product of the deleted factors on these joint variables. The full law is recovered by reweighting by $F/\mathbb E F$. Each block meeting $D$ has at least $m-2$ outside coordinates, and two such distinct blocks together have at least $2m-5$ outside coordinates. Thus (2) gives the failure bounds of (3). The singleton factors have zero failure indicators. There are polynomially many factors meeting $D$, so (3) applies and $\mathbb E F=1+O_*(p^{3/4})$.

Each individual factor misses a bit of $D$, since no block contains $D$ and $|D|\ge 2$. Therefore the expectation of $\chi_S$ multiplied by the constant or any first-order term $F_j-1$ vanishes by averaging over that bit. By (3),
$$
|\mathbb E_\mu\chi_S|
=\frac{|\mathbb E(F\chi_S)|}{\mathbb E F}
=O_*(p^{3/2})\le p m^{-10}.
$$
This proves property 2 and the lemma.
