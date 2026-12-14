# Exact threshold weights at growing affine dimension

*Research draft, 14 December 2026.*

For $1\le k<n$ let $E(n,k)$ be the largest, over exact threshold functions on $\{0,1\}^n$ whose 1-set has real affine dimension $k$, of the smallest possible $\max_i|w_i|$ in a representation
$$
f(x)=1\quad\Longleftrightarrow\quad \sum_i w_i x_i=t,\qquad w_i,t\in\mathbb Z.
$$
The threshold $t$ is separate from the weights, as in [1]. Logarithms are binary.

**Theorem.** Uniformly for $1\le k<n$,
$$
\log E(n,k)
\ \le\ k\log(n/\sqrt k)
   +O\!\left(\frac{k\log(2k)}{\log\log(4k)}\right).
\tag{1}
$$
In particular $\log E(n,k)\le k\log(n/\sqrt k)+o(k\log k)$ as $k\to\infty$, with no restrictions on $n$ beyond $n>k$. For the threshold as well one always has $|t|\le n\max_i|w_i|$ in the constructed representations.

Babai, Hansen, Podolskii and Sun [1, Theorem 4] give the lower bound $(\lfloor n/k\rfloor^k-1)/(2k)$ and the upper bound $n^{2^k}$. Their journal version [1, §1.1] records the improvement by Chen, Hu and Sun [2] to $k^{O(k^2)}n^k$, which already settles the order for fixed $k$. Their conclusion highlights the remaining gap for nonconstant $k$. The improvement in (1) is in this **joint** range. It gives the leading logarithmic asymptotic when $\log k=o(\log n)$, using their lower bound. We do not claim those two bounds match for every relative growth rate.

## 1. Integer coordinates and a small set of marked positions

Flip coordinates carrying a 1 at some point of the 1-set. Undoing this transformation only changes weight signs and the threshold. In the new coordinates the affine span is a linear space $V$, and its intersection with the cube is exactly the 1-set, since the original defining hyperplane contains that span. Choose a binary $k\times n$ matrix of basis rows of $V$.

Delete zero columns for now, writing $A$ for the remaining $k\times n'$ matrix and $a_i$ for its columns. Thus $n'\le n$. Let $B$ be the matrix on an ordered set $I$ of $k$ columns of maximum absolute determinant
$$
\Delta=|\det B|\le k^{k/2}.
$$
By Cramer's rule every entry of $B^{-1}A$ has magnitude at most 1.

There is a set $J$ of $h$ additional column indices such that $I\cup J$ generates the full column lattice $\Lambda=\sum_i\mathbb Z a_i$ and
$$
h=O\left(\frac{k\log(2k)}{\log\log(4k)}\right).
\tag{2}
$$
Indeed, the finite abelian group $H=\Lambda/B\mathbb Z^k$ has order at most $\Delta$. For every prime $\ell$ dividing its order, take a subset of columns giving a basis of $H/\ell H$ over $\mathbb F_\ell$, of size $r_\ell\le k$ because $\Lambda$ has rank $k$. Their union generates $H$: otherwise the nonzero finite quotient by this union would have a quotient of prime order, contradicting one of the spanning conditions. Also $\sum_\ell r_\ell\log\ell\le\log|H|$, since the order $\ell^{r_\ell}$ divides $|H|$. The primes at most $\sqrt{\log(2k)}$ contribute at most $k\sqrt{\log(2k)}$ indices; the remaining primes contribute at most $2\log\Delta/\log\log(2k)$ when $k\ge2$. For $k=1$ the quotient is trivial. This proves (2).

## 2. A small collection of residual vectors

For a Boolean vector $x$ on the retained positions put
$$
u=B^{-T}x_I,\qquad y=A^Tu,\qquad
R(x)=\big(A(x-y),\ (x-y)_J\big)\in\mathbb Q^{m},
\quad m=k+h .
$$
Here $x_I$ uses the pivot order, and $J$ is given any fixed order. The vector $y$ is the unique member of the row space agreeing at $I$. We claim
$$
R(x)=0\quad\Longleftrightarrow\quad x=y.
\tag{3}
$$
If the residual vanishes, then $u^\top a_i$ is integral at $I\cup J$, hence on every column by lattice generation. Take $v=\mathbf1/(k+1)$, so $0<v^\top a_i<1$ for each retained column. From the first $k$ residual coordinates,
$$
0=(v-u)^\top A(x-y)=\sum_i(v^\top a_i-y_i)(x_i-y_i).
$$
Every summand is nonnegative, and is positive when $x_i\ne y_i$, because $x_i\in\{0,1\}$ and $y_i$ is integral. This proves (3).

The number of possible residuals is at most
$$
2^m\binom{n+k}{k}k^{k/2}
\ \le\ 2^m(2e n/\sqrt{k})^k.
\tag{4}
$$
In fact the residual is determined by $x_{I\cup J}$ and $Ax$. All $Ax$ are integer points of $\sum_i[0,a_i]$. The disjoint half-open unit cubes at these points fit inside the zonotope enlarged by the $k$ standard unit segments. Its volume is the sum of the absolute determinants on $k$ generators, hence at most $\binom{n+k}{k}k^{k/2}$ by Hadamard. For the volume formula, adding a segment of length $l$ increases the volume by $l$ times the volume of the perpendicular projection, by integrating lengths of parallel sections. Induction on dimension and the number of segments gives the determinant sum, including initially lower-dimensional sums.

Finally $\Delta R(x)$ is integral and
$$
\|\Delta R(x)\|_\infty\le \Delta n(k+1),
\tag{5}
$$
since $|y_i|\le k$ by the choice of pivots.

## 3. A separating line and a short integral lift

Put $P_0=2^m(16n/\sqrt k)^k$. By Bertrand's postulate choose a prime $p$ with $P_0<p\le 2\lceil P_0\rceil$. This exceeds both (4) and (5); for (5) use $n\ge k$, $\Delta\le k^{k/2}$ and $16^k>k(k+1)$. In particular no nonzero $\Delta R(x)$ becomes zero modulo $p$.

For each nonzero residual the linear equation $z^\top\Delta R(x)=0$ cuts out a proper hyperplane of $\mathbb F_p^m$. There are fewer than $p$ of these, so their union does not cover $\mathbb F_p^m$. Take a nonzero point outside the union, and let $\ell$ be its span. **Every nonzero point of this line** separates all the nonzero residuals modulo $p$.

For an integer vector $(c,d)\in\mathbb Z^k\times\mathbb Z^h$, define
$$
\mathcal L=\{(c,d): AA^Tc+A_Jd\in B\mathbb Z^k\}.
$$
This is a lattice of index at most $\Delta$, by mapping to $\mathbb Z^k/B\mathbb Z^k$. For such vectors the functional $(c,d)^\top R(x)$ has integral coefficients, since
$$
(c,d)^\top R(x)=a^\top x-(B^{-1}Aa)^\top x_I,
\qquad a=A^Tc+\iota_J d,
\tag{6}
$$
where $\iota_J$ inserts zeros outside $J$.

The intersection of $\mathcal L$ with the inverse image of $\ell$ modulo $p$ has index at most $\Delta p^{m-1}$ in $\mathbb Z^m$. Consider the nonnegative integer vectors in the box
$$
0\le c_i\le \frac{pk}{2n},\qquad 0\le d_j\le\frac p2.
$$
There are more than $\Delta p^{m-1}$ of them, since
$$
\left(\frac{pk}{2n}\right)^k\left(\frac p2\right)^h
>\Delta p^{m-1}
\quad\Longleftrightarrow\quad
p>2^m\Delta(n/k)^k,
$$
which follows from the choice of $p$. Two such points are in the same coset of the intersection lattice. Their difference $(c,d)$ is nonzero, belongs to $\mathcal L$, and reduces into $\ell$. All its coordinates have absolute value at most $p/2$ because $k\le n$. Thus its reduction is **not zero** modulo $p$. For every nonzero residual we get $(c,d)^\top\Delta R(x)\ne0\bmod p$, and in particular $(c,d)^\top R(x)\ne0$ over the rationals. Equations (3) and (6) give the desired single integral equation.

## 4. Sizes

We have $\|a\|_1\le p(k^2+h)/2$ in (6). Since the entries of $B^{-1}A$ have absolute value at most one, the final vector of weights on retained positions has sum of absolute values at most
$$
S=(k+1)p(k^2+h)/2 .
$$
Give each deleted position the same positive integer weight $\lfloor S\rfloor+1$. Any selected deleted position now makes the homogeneous equation impossible, as required. Undoing the initial coordinate flips preserves maximum weight and gives an integer threshold of magnitude at most $n$ times that weight. Using the choice of $p$ and (2) proves (1). $\square$

## Sources

1. L. Babai, K. A. Hansen, V. V. Podolskii and X. Sun, [*Weights of exact threshold functions*](https://doi.org/10.1070/IM9113), Izvestiya: Mathematics **85** (2021), 1039–1059, especially Theorem 4 and §1.1 on p. 1042, and §4 on p. 1057. The [older author manuscript](https://homepage.mi-ras.ru/~podolskii/files/ExactWeights.pdf) does not contain the later comparison in §1.1.
2. X. Chen, G. Hu and X. Sun, [*A better upper bound on weights of exact threshold functions*](https://doi.org/10.1007/978-3-642-20877-5_13), TAMC 2011, LNCS **6648**, 124–132.
