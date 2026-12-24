# An almost linear lower bound for cardinality-normalized discrete slicing

Research draft. Proposed argument, pending independent review.

**Theorem.** For all sufficiently large $n$ there is an origin-symmetric, full-dimensional lattice polytope $K\subset\mathbb R^n$ with exactly $2n^5+1$ lattice points, such that
$$
 \frac{G(K)^{(n-1)/n}}{\displaystyle\max_{H\ {\rm affine\ hyperplane}}G(K\cap H)}
 \ \ge\ c\,\frac n{\sqrt{\log n}},
 \qquad G(S)=\#(S\cap\mathbb Z^n),
$$
with an absolute $c>0$.

This concerns **cardinality** normalization, not Koldobsky's inequality with a volume factor. [Freyer–Henk, *Bounds on the Lattice Point Enumerator via Slices and Projections*, Theorem 1.4 and the next paragraph](https://doi.org/10.1007/s00454-021-00310-7) give an $O(n)$ upper bound for origin-symmetric bodies in this affine hyperplane problem and examples requiring $\Omega(\sqrt n)$. The theorem narrows the gap to a factor of order $\sqrt{\log n}$. It also applies when the hyperplanes are required to be central.

We work in a convenient unimodular lattice $\Lambda$, changing it to $\mathbb Z^n$ by a linear map at the end. The construction uses random generators but the key constraint is on their **whole convex hull**: no other nonzero lattice points will occur.

## 1. Choice of lattice and elementary Gaussian estimates

Write $\|\cdot\|$ for the Euclidean norm and put $\ell=1/10$. Choose a covolume-one lattice with
$$
 \lambda_1(\Lambda),\ \lambda_1(\Lambda^\star)\ \ge\ \ell\sqrt n, \tag{1}
$$
where $\lambda_1$ is shortest nonzero Euclidean length. Here is a direct existence argument. For fixed $n\ge2$ let $p$ tend to infinity through primes and take a uniform subspace $C\subset\mathbb F_p^n$ of dimension $k=\lfloor n/2\rfloor$. The lattice
$$
 \Lambda=p^{-(n-k)/n}\{z\in\mathbb Z^n:z\bmod p\in C\}
$$
has covolume one; its dual is $p^{-k/n}$ times the preimage of $C^\perp$, by the pairing and covolume. In the first lattice the expected number of nonzero points in the ball of radius $\ell\sqrt n$ tends to the volume of that ball. Indeed nonzero multiples of $p$ are eventually out of the unscaled ball of radius $p^{(n-k)/n}\ell\sqrt n$, and each nonzero residue belongs to $C$ with probability $(p^k-1)/(p^n-1)$. Now use the ordinary volume limit for a dilated ball. The same holds for the dual by uniformity of $C^\perp$. The sum of limiting expectations is at most $2(\ell\sqrt{2\pi e})^n<1$ by the Gaussian volume bound. This proves (1).

For a discrete set $S$ write $\rho_s(S)=\sum_{x\in S}\exp(-\pi\|x\|^2/s^2)$. We use independent samples with
$$
 \mathbb P(X=x)=e^{-\pi\|x\|^2/s^2}/\rho_s(\Lambda)\qquad(x\in\Lambda).
$$
Poisson summation of a Gaussian gives
$$
 \rho_s(\Lambda+y)\le\rho_s(\Lambda)
 =s^n\sum_{w\in\Lambda^\star}e^{-\pi s^2\|w\|^2}\ge s^n,\qquad
 \phi_s(t):=\mathbb E e^{2\pi i t\cdot X}
 =\frac{\sum_{w\in\Lambda^\star}e^{-\pi s^2\|w-t\|^2}}
 {\sum_{w\in\Lambda^\star}e^{-\pi s^2\|w\|^2}} .
 \tag{2}
$$
For comparison see the discrete Gaussian preliminaries of [Regev, *A Note on Koldobsky's Lattice Slicing Inequality*, §2](https://arxiv.org/pdf/1608.04945#page=2).

We spell out the uniform tails used below. For $s\ge100$ and any $t$, the sum of the numerator terms of (2) with $\|w-t\|\ge\ell\sqrt n/4$ is at most $e^{-s^2n/1000}$. Indeed the shell with radii $j\ell\sqrt n/4$ to $(j+1)\ell\sqrt n/4$ for $j\ge1$ has at most $(1+(j+1)/2)^n\le(2j)^n$ points by disjoint balls using (1). Thus the tail is at most
$$
 \sum_{j\ge1}(2j)^n e^{-\pi s^2 n j^2/1600}
 \le\sum_{j\ge1}e^{-s^2 n j^2/600}\le e^{-s^2n/1000}.
$$
In particular $\rho_s(\Lambda)\le2s^n$ for $s\ge100$. Also, for $s\ge200$ and $\|t\|\le\ell\sqrt n/4$,
$$
 0\le \phi_s(t)\le (1+e^{-s^2n/2000})\, e^{-\pi s^2\|t\|^2}, \tag{3}
$$
by factoring out the $w=0$ term and using $\|w-t\|^2-\|t\|^2\ge\|w\|^2/2$ for every nonzero $w$, then applying the tail bound at $s/\sqrt2$.

For a real linear combination $Y=\sum_i b_i X_i$ of independent samples put $\sigma=s(\sum b_i^2)^{1/2}$. Completing the square and using the shifted sum in (2) gives $\mathbb E e^{2\pi t\cdot Y}\le e^{\pi\sigma^2\|t\|^2}$. Integrating at $t=z/(\sqrt2\sigma)$ against $e^{-\pi\|z\|^2}dz$ for $\sigma>0$ gives $\mathbb E\exp(\pi\|Y\|^2/(2\sigma^2))\le 2^{n/2}$. Hence
$$
 \mathbb P(\|Y\|>2\sigma\sqrt n)\le e^{-5n}. \tag{4}
$$
For $\sigma=0$ this is immediate.

## 2. A small-ball estimate modulo the lattice

From here on set
$$
 m=n^5,\quad s=10^{-12}\sqrt{n/\log n},\quad
 \delta=10^{-10},\quad a=10^{-3}.
$$
All assertions are for sufficiently large $n$, in particular $s\ge10^4$. For **any fixed** coefficients $|b_i|\le1/2$ and $Y=\sum_{i=1}^m b_i X_i$ we claim
$$
 \mathbb P\big(\operatorname{dist}(Y,\Lambda\setminus\{0\})\le\delta\sqrt n\big)
 \le e^{-n/2}. \tag{5}
$$
This bound is uniform in the coefficients. The exclusion of zero is important for small $\sigma$.

**Small total scale.** If $\sigma<a$, outside the exceptional event of (4) the norm is at most $2a\sqrt n$, too small to be within $\delta\sqrt n$ of any nonzero lattice point by (1).

**One large coefficient.** Suppose some $b=|b_i|\ge a/s$. Condition on all other samples. By symmetry we must bound the chance that $bX+z$ is within $\delta\sqrt n$ of the lattice for an arbitrary fixed $z$. For each candidate $y\in\Lambda$ there are at most $(1+20\delta/b)^n$ possible preimages in $\Lambda$, by packing disjoint balls of radius $\ell\sqrt n/2$ in the ball of radius $(\delta/b+\ell/2)\sqrt n$ about $(y-z)/b$. Each such $x$ has
$$
 b^2\|x\|^2\ge 0.9\|y-z\|^2-9\delta^2 n
$$
by the squared triangle inequality with weights. Summing Gaussian masses and using (2), and increasing a Gaussian parameter to $100$ if necessary, bounds the probability by
$$
 \begin{aligned}
 &(1+20\delta/b)^n s^{-n} e^{9\pi(\delta/a)^2 n}
     \rho_{bs/\sqrt{0.9}}(\Lambda-z)\\
 &\qquad\le 2\left[e^{9\pi(\delta/a)^2}(1+20\delta/b)
       \max\{b/\sqrt{0.9},100/s\}\right]^n\le 2(0.54)^n .
 \end{aligned}
$$
Indeed $(b+20\delta)/\sqrt{0.9}<0.53$ and $100/s+2000\delta/a\le0.0102$. This gives (5) for large $n$.

**Many small coefficients.** Suppose $\sigma\ge a$ but $s|b_i|<a$ for all $i$. Select a subset $I$ by accumulating squared scales until
$$
 a\le\sigma_I=s\left(\sum_{i\in I}b_i^2\right)^{1/2}<\sqrt2\,a .
$$
Condition on all samples outside $I$, with their contribution now a fixed vector $z$. Write $Y_I=\sum_{i\in I}b_iX_i$. Outside an event of conditional probability at most $e^{-5n}$ we have $\|Y_I\|\le2\sqrt2\,a\sqrt n$. There is at most one candidate $y\in\Lambda$ within $(2\sqrt2\,a+\delta)\sqrt n$ of $z$, by (1). It remains to bound a small-ball probability for $Y_I$ about the fixed target $y-z$; the norm restriction is no longer needed for this bound.

Put $r=10^{-5}$. For any $u\in\mathbb R^n$, Gaussian majorization of the indicator and Fourier inversion give
$$
 \mathbb P(\|Y_I-u\|\le\delta\sqrt n)
 \le e^{\pi(\delta/r)^2 n}r^n
 \int_{\mathbb R^n}e^{-\pi r^2\|\xi\|^2}
                   \prod_{i\in I}|\phi_s(b_i\xi)|\,d\xi .
$$
For $\|\xi\|\le2\sqrt n/r$, every $\|b_i\xi\|\le2a\sqrt n/(sr)\le\ell\sqrt n/4$. Thus (3) bounds the product by $2e^{-\pi a^2\|\xi\|^2}$ since $(1+e^{-s^2 n/2000})^m\le2$. Outside this region use one for the product; the normalized Gaussian tail is at most $e^{-5n}$ by the same calculation as (4). The displayed probability is bounded by $e^{\pi(\delta/r)^2n}(2(r/a)^n+e^{-5n})<e^{-3n}$. Including the exceptional norm event proves (5).

## 3. Excluding all other lattice points

Set $P=\operatorname{conv}\{\pm X_i:1\le i\le m\}$ and $q=\lfloor n/(100\log n)\rfloor$. With probability tending to one every $\|X_i\|\le2s\sqrt n$ by (4), and the $X_i$ are nonzero and distinct up to sign, since (2) bounds each atom by $s^{-n}$, allowing a union bound over all pairs.

On the norm event, every $x\in P$ is within $\delta\sqrt n$ of the average of some ordered $q$-tuple of signed generators, with repetitions allowed. Indeed condition on the realized generators, take a probability distribution on them with mean $x$ and average $q$ independent draws. The mean squared error is at most $4s^2 n/q$, and $2s/\sqrt q\le 2\cdot10^{-12}\sqrt{200}<\delta$ for large $n$. This is an existence argument for each $x$ using the same finite list of tuples.

Now consider any **fixed tuple of signed indices** from that list. Its average is $\sum_i c_i X_i$ where $c_i$ is the signed net multiplicity divided by $q$, so $\sum_i |c_i|\le1$. Round each $c_i$ to a nearest integer $d_i$ with ties toward zero. At most one $|c_i|$ can be strictly above $1/2$, so $z_0=\sum_i d_iX_i$ is zero or one signed generator. The coefficients $b_i=c_i-d_i$ have absolute values at most $1/2$. If this tuple average lies within $\delta\sqrt n$ of a lattice point not in $\{0,\pm X_1,\ldots,\pm X_m\}$, subtracting $z_0$ puts $\sum_i b_iX_i$ within that distance of a **nonzero** lattice point. This implication is deterministic, even though $z_0$ is random. Bound its probability by (5); all repeats have been combined before using independence of the $X_i$.

There are at most $(2m)^q\le e^{0.06n}$ tuples. Thus the union bound costs at most $e^{-0.44n}$, without conditioning on the norm or distinctness events. It follows that with probability tending to one,
$$
 P\cap\Lambda=\{0,\pm X_1,\ldots,\pm X_m\},
 \qquad \#(P\cap\Lambda)=2m+1 . \tag{6}
$$

## 4. Every affine hyperplane

First we bound the one-sample probability of any fixed affine hyperplane by
$$
 p_0=\frac{50}{s\sqrt n}. \tag{7}
$$
Any nonempty lattice intersection with such a hyperplane lies in a lattice hyperplane $\{x:u\cdot x=k\}$ for some $0\ne u\in\Lambda^\star$ and integer $k$: take an integral normal to the proper span of the differences in lattice coordinates. Since $u\cdot X$ is integer-valued, Fourier inversion and (2) give
$$
 \mathbb P(u\cdot X=k)\le\int_0^1\phi_s(tu)\,dt .
$$
Terms at distance at least $\ell\sqrt n/4$ from $tu$ contribute at most $e^{-s^2n/1000}$ in total, by Section 1. Among dual lattice points closer than that to the segment $[0,u]$, the projections on its supporting line have pairwise separations at least $\ell\sqrt n/2$ by (1), since their perpendicular components differ by at most $\ell\sqrt n/2$. These projections range over an interval of length at most $\|u\|+\ell\sqrt n/2$. There are at most $4\|u\|/(\ell\sqrt n)$ such points because $\|u\|\ge\ell\sqrt n$. Each contributes at most $1/(s\|u\|)$ to the integral by integration along the full line, dropping the perpendicular component of the squared distance. This proves (7).

We finally make the bound simultaneous, without a union bound over unbounded normals. For each nonempty index set $I$ of size at most $n$, condition on $(X_i)_{i\in I}$ and choose a deterministic affine hyperplane containing their affine span (for instance the first eligible lattice hyperplane in a fixed enumeration). Among the other indices the number in that chosen hyperplane is a binomial variable of mean at most $mp_0$. The probability it exceeds $4mp_0$ is at most $\exp(-mp_0)$ by the exponential moment bound at parameter one. There are at most $(m+1)^n$ index sets and $mp_0\gg n\log(m+1)$, so with probability tending to one no such choice exceeds this threshold.

For an arbitrary affine hyperplane containing any samples, choose an affine basis of those samples, with index set $I$ of size at most $n$. The hyperplane selected for $I$ contains **all** the samples in the original hyperplane. Therefore every affine hyperplane contains at most $4mp_0+n\le5mp_0$ of the $X_i$. Applying the same statement to its reflection accounts for the negatives, and (6) bounds the full lattice intersection with $P$ by $10mp_0+1$.

All events needed hold simultaneously with positive probability for sufficiently large $n$. In particular $P$ is full-dimensional since $5p_0<1$. Map $\Lambda$ linearly onto $\mathbb Z^n$ and $P$ onto $K$. This preserves counts and affine hyperplanes. Since $(2m+1)^{1/n}\to1$ and $1/p_0=s\sqrt n/50$, the asserted bound follows.
