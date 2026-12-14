# Sharp linear order for cardinality-normalized discrete hyperplane slicing

Research draft. Proposed argument, pending independent review.

**Theorem.** For every sufficiently large $n$ there is an origin-symmetric, full-dimensional lattice polytope $K\subset\mathbb R^n$ satisfying
$$
 N:=G(K)=\exp(O(\log n\log\log n)),\qquad
 \max_{H\ {\rm affine\ hyperplane}}G(K\cap H)\le C\,N/n,
 \qquad G(S)=\#(S\cap\mathbb Z^n),
$$
with an absolute $C$. Consequently
$$
 \frac{G(K)^{(n-1)/n}}{\displaystyle\max_{H\ {\rm affine\ hyperplane}}G(K\cap H)}
 \ge c\,n
$$
for an absolute $c>0$.

This concerns **cardinality** normalization, not Koldobsky's inequality with a volume factor. [Freyer–Henk, *Bounds on the Lattice Point Enumerator via Slices and Projections*, Theorems 1.4 and 1.5](https://doi.org/10.1007/s00454-021-00310-7) give an $O(n)$ upper bound for origin-symmetric bodies in this affine hyperplane problem and examples requiring $\Omega(\sqrt n)$. The theorem shows that their symmetric upper bound has sharp order. The lower bound also holds when one restricts to central hyperplanes. No claim is made here that the nonsymmetric affine upper bound of Theorem 1.4 has sharp order.

We use a covolume-one lattice $\Lambda$, changing it to $\mathbb Z^n$ by a linear map at the end. Our polytope is a **Minkowski sum** of symmetric hulls of discrete Gaussian samples. Large-scale layers have few samples, keeping down the cost of excluding unintended lattice points. Smaller-scale layers have many samples, ensuring uniform regularity of all one-dimensional projections. The sum will have exactly the lattice points obtained by independently choosing one signed sample or zero from each layer, without repetitions of the resulting points. Their uniform counting measure can thus be studied by convolution.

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

For a real linear combination $Y=\sum_i b_i X_i$ of independent samples of possibly different parameters $s_i$ put $\sigma=(\sum_i b_i^2s_i^2)^{1/2}$. Completing the square and using the shifted sum in (2) gives $\mathbb E e^{2\pi t\cdot Y}\le e^{\pi\sigma^2\|t\|^2}$. Integrating at $t=z/(\sqrt2\sigma)$ against $e^{-\pi\|z\|^2}dz$ for $\sigma>0$ gives $\mathbb E\exp(\pi\|Y\|^2/(2\sigma^2))\le 2^{n/2}$. Hence
$$
 \mathbb P(\|Y\|>2\sigma\sqrt n)\le e^{-5n}. \tag{4}
$$
For $\sigma=0$ this is immediate.

## 2. A small-ball estimate modulo the lattice

From here on set
$$
 \delta=10^{-10},\quad a=10^{-3}.
$$
All assertions are for sufficiently large $n$. Let $m\le n^6$ and let $X_i$ be independent discrete Gaussians on $\Lambda$ of parameters $s_i\ge10^4$. For **any fixed** coefficients $|b_i|\le1/2$ and $Y=\sum_{i=1}^m b_i X_i$ we claim
$$
 \mathbb P\big(\operatorname{dist}(Y,\Lambda\setminus\{0\})\le\delta\sqrt n\big)
 \le e^{-n/2}. \tag{5}
$$
This bound is uniform in the coefficients. The exclusion of zero is important for small $\sigma$.

**Small total scale.** If $\sigma<a$, outside the exceptional event of (4) the norm is at most $2a\sqrt n$, too small to be within $\delta\sqrt n$ of any nonzero lattice point by (1).

**One large coefficient.** Suppose some $b=|b_i|\ge a/s_i$. Write $s=s_i$. Condition on all other samples. By symmetry we must bound the chance that $bX+z$ is within $\delta\sqrt n$ of the lattice for an arbitrary fixed $z$. For each candidate $y\in\Lambda$ there are at most $(1+20\delta/b)^n$ possible preimages in $\Lambda$, by packing disjoint balls of radius $\ell\sqrt n/2$ in the ball of radius $(\delta/b+\ell/2)\sqrt n$ about $(y-z)/b$. Each such $x$ has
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

**Many small coefficients.** Suppose $\sigma\ge a$ but $s_i|b_i|<a$ for all $i$. Select a subset $I$ by accumulating squared scales until
$$
 a\le\sigma_I=\left(\sum_{i\in I}b_i^2 s_i^2\right)^{1/2}<\sqrt2\,a .
$$
Condition on all samples outside $I$, with their contribution now a fixed vector $z$. Write $Y_I=\sum_{i\in I}b_iX_i$. Outside an event of conditional probability at most $e^{-5n}$ we have $\|Y_I\|\le2\sqrt2\,a\sqrt n$. There is at most one candidate $y\in\Lambda$ within $(2\sqrt2\,a+\delta)\sqrt n$ of $z$, by (1). It remains to bound a small-ball probability for $Y_I$ about the fixed target $y-z$; the norm restriction is no longer needed for this bound.

Put $r=10^{-5}$. For any $u\in\mathbb R^n$, Gaussian majorization of the indicator and Fourier inversion give
$$
 \mathbb P(\|Y_I-u\|\le\delta\sqrt n)
 \le e^{\pi(\delta/r)^2 n}r^n
 \int_{\mathbb R^n}e^{-\pi r^2\|\xi\|^2}
                   \prod_{i\in I}|\phi_{s_i}(b_i\xi)|\,d\xi .
$$
For $\|\xi\|\le2\sqrt n/r$, every $\|b_i\xi\|\le2a\sqrt n/(s_i r)\le\ell\sqrt n/4$. Thus (3) bounds the product by $2e^{-\pi a^2\|\xi\|^2}$ since $\prod_{i\in I}(1+e^{-s_i^2 n/2000})\le2$. Outside this region use one for the product; the normalized Gaussian tail is at most $e^{-5n}$ by the same calculation as (4). The displayed probability is bounded by $e^{\pi(\delta/r)^2n}(2(r/a)^n+e^{-5n})<e^{-3n}$. Including the exceptional norm event proves (5).

## 3. Multiscale sumset and exclusion of extra lattice points

Write $\log$ for natural logarithms. Put
$$
 h=\left\lceil\log_2\sqrt{\log n}\right\rceil,\quad
 \gamma=10^{-16},\quad \beta=10^{-5},\quad
 s_i=\gamma\sqrt n\,2^{-i}\quad(0\le i\le h).
$$
Use the following numbers of generators and averaging denominators:
$$
 \begin{aligned}
 m_i&=n16^i,\quad &q_i&=\lfloor\beta n2^{-i}\rfloor &&(0\le i<h),\\
 m_h&=n^5,\quad &q_h&=\lfloor\beta n/\log n\rfloor .
 \end{aligned}
$$
In particular $\sum_i m_i\le n^6$, all $s_i\ge10^4$, and each $q_i$ is at least half the quantity rounded down for large $n$. Independently sample $X_{i,t}$, $1\le t\le m_i$, from the law of Section 1 with parameter $s_i$. Define
$$
 B_i=\{0,\pm X_{i,t}:1\le t\le m_i\},\qquad
 B=\sum_{i=0}^h B_i,\qquad P=\sum_{i=0}^h\operatorname{conv} B_i .
$$
Here both sums are Minkowski sums. With probability tending to one we have
$$
 P\cap\Lambda=B,\qquad
 \#B=N:=\prod_{i=0}^h(2m_i+1)=\exp(O(\log n\log\log n)). \tag{6}
$$

First, $B\subset P\cap\Lambda$ always. There are $N$ formal choices of one signed index or zero per layer. Two different choices having the same sum would give a nontrivial integer relation with coefficients among $0,\pm1,\pm2$. For any fixed pair of choices, condition on all but one sample with nonzero coefficient. At most one value of that sample works, with probability at most $s_h^{-n}$ by (2). The union bound $N^2s_h^{-n}=o(1)$ proves the distinctness assertion, including within each layer.

Also, with probability tending to one all $\|X_{i,t}\|\le2s_i\sqrt n$ by (4). On this event every $x\in P$ is within $\delta\sqrt n$ of some sum of layer averages, each average using $q_i$ signed indices in layer $i$, with repetitions allowed. Indeed write $x=\sum x_i$ with $x_i\in\operatorname{conv} B_i$. Condition on the realized generators. Represent $x_i$ as the mean of a distribution on the signed generators, which already have zero in their convex hull. The average of $q_i$ independent draws has mean squared distance from $x_i$ at most $4s_i^2 n/q_i$. Thus one can choose such an average separately for each layer, with total error at most
$$
 \sqrt n\sum_{i=0}^h\frac{2s_i}{\sqrt{q_i}}
 \le 2\gamma\sqrt{2/\beta}\left(1+\sum_{i\ge0}2^{-i/2}\right)\sqrt n
 <\delta\sqrt n,
$$
where the last layer uses $2^h\ge\sqrt{\log n}$.

Only multisets matter. The number of possible lists of signed indices, one multiset per layer, is at most
$$
 \left(\prod_{i<h}\binom{2m_i+q_i-1}{q_i}\right)(2m_h)^{q_h}\le e^{0.01n}.
$$
Indeed the logarithm is bounded by
$$
 \beta n\sum_{i<h}2^{-i}\log\big(e(1+4\cdot32^i/\beta)\big)+6\beta n
 \le\beta n\big(2(1+\log(5/\beta)+\log32)+6\big).
$$
In particular we do not pay for all orderings at the large scales.

Now fix such a list, without conditioning on any event. The sum of its averages is $\sum c_{i,t}X_{i,t}$ where $c_{i,t}$ is the signed net multiplicity divided by $q_i$. We have $\sum_t|c_{i,t}|\le1$ in each layer. Round each $c_{i,t}$ to a nearest integer $d_{i,t}$, with ties toward zero. At most one coefficient per layer can have absolute value strictly above $1/2$, and no coefficient exceeds one in absolute value. Thus $z_0=\sum d_{i,t}X_{i,t}\in B$, and all residual coefficients $b_{i,t}=c_{i,t}-d_{i,t}$ have absolute values at most $1/2$. If the sum of averages lies within $\delta\sqrt n$ of any lattice point outside $B$, subtracting $z_0$ puts the residual combination within that distance of a **nonzero** lattice point. This implication is deterministic, even though $B$ and $z_0$ are random. Estimate (5) applies to the residual: all repeated indices have been combined before using independence. The union bound over the lists now costs at most $e^{-0.49n}$. Together with the norm and distinctness events this proves (6).

Consequently the uniform distribution on $P\cap\Lambda$ on the event (6) is the convolution of the empirical measures
$$
 \nu_i=\frac{\delta_0+\sum_{t=1}^{m_i}(\delta_{X_{i,t}}+\delta_{-X_{i,t}})}{2m_i+1}\qquad(0\le i\le h),
$$
where $\delta_x$ denotes a point mass. We next control this convolution in every direction relevant to lattice slices.

## 4. Gaussian profiles for projections

We use directions $w=u/\|u\|$ with $0\ne u\in\Lambda^\star$. These suffice: any nonempty lattice intersection with an affine hyperplane is contained in a hyperplane $\{x:u\cdot x=k\}$ for such a $u$ and some integer $k$. Indeed take an integral normal to the proper span of differences in lattice coordinates.

For a sample $X$ of parameter $s\ge10^4$, we claim that for every such $w$ and all $t\in\mathbb R$,
$$
 \mathbb P(w\cdot X=t)\le\frac{50}{s\sqrt n}\exp(-\pi t^2/s^2). \tag{7}
$$
First consider $t=0$. Since $u\cdot X$ is integer-valued, Fourier inversion and (2) give
$$
 \mathbb P(u\cdot X=0)=\int_0^1\phi_s(vu)\,dv .
$$
Terms at distance at least $\ell\sqrt n/4$ from $vu$ contribute at most $e^{-s^2n/1000}$ in total, by Section 1. Among dual lattice points closer than that to the segment $[0,u]$, the projections on its supporting line have pairwise separations at least $\ell\sqrt n/2$ by (1), since their perpendicular components differ by at most $\ell\sqrt n/2$. These projections range over an interval of length at most $\|u\|+\ell\sqrt n/2$. There are at most $4\|u\|/(\ell\sqrt n)$ such points because $\|u\|\ge\ell\sqrt n$. Each contributes at most $1/(s\|u\|)$ to the integral by integration along the full line, dropping the perpendicular component of the squared distance. This gives the central bound $40/(s\sqrt n)+e^{-s^2n/1000}\le 50/(s\sqrt n)$ uniformly even for arbitrarily long dual vectors.

For any other nonempty slice the lattice points on it are $tw+y+\Gamma$, where $y\in w^\perp$ and $\Gamma=\Lambda\cap w^\perp$ is a full lattice in $w^\perp$. The Gaussian sum is $e^{-\pi t^2/s^2}\rho_s(y+\Gamma)$, with $\rho_s(y+\Gamma)\le\rho_s(\Gamma)$ by Poisson summation in that subspace. This proves (7).

We also need a smoothing estimate. For $A\ge s/2$, all unit $w$, and all $t\in\mathbb R$,
$$
 \mathbb E\exp(-\pi(t-w\cdot X)^2/A^2)
 \le(1+e^{-s^2n/5000})\,\frac A{\sqrt{A^2+s^2}}\,
                  \exp\big(-\pi t^2/(A^2+s^2)\big). \tag{8}
$$
Indeed, completing the square gives
$$
 \|x\|^2/s^2+(t-w\cdot x)^2/A^2
 =(x-z)^TM(x-z)+t^2/(A^2+s^2),
\quad M=s^{-2}I+A^{-2}ww^T,\quad z=\frac{s^2t}{A^2+s^2}w.
$$
By Poisson summation the shifted Gaussian sum for the matrix $M$ is at most
$$
 (\det M)^{-1/2}\sum_{\lambda\in\Lambda^\star}
                      e^{-\pi\lambda^TM^{-1}\lambda}.
$$
The least eigenvalue of $M^{-1}$ is $s^2 A^2/(A^2+s^2)\ge s^2/5$, so the sum over nonzero $\lambda$ is at most $e^{-s^2n/5000}$ by Section 1 at scale $s/\sqrt5$. Now $(\det M)^{-1/2}=s^n A/\sqrt{A^2+s^2}$ and $\rho_s(\Lambda)\ge s^n$. This proves (8), keeping the exact leading coefficient needed for repeated smoothing.

## 5. Uniform approximation by the signed empirical measures

For each $i$ let $\mu_i$ denote the actual law of one sample of parameter $s_i$. With probability tending to one, simultaneously for all $i$, every unit $w$ and every real interval $J$ (including singletons),
$$
 \big|\nu_i\{x:w\cdot x\in J\}-\mu_i\{x:w\cdot x\in J\}\big|
 \le E_i:=C_0\sqrt{\frac{n\log(4em_i/n)}{m_i}} \tag{9}
$$
with an absolute constant $C_0$. In particular the same bound holds for the absolute difference of expectations of any function $x\mapsto e^{-\pi(t-w\cdot x)^2/A^2}$ by integrating its superlevel sets.

Here are details of the uniform estimate. It is enough first to bound the deviation for halfspaces using the ordinary unsigned sample of size $m=m_i$. One can restrict to a countable class: on every finite set of lattice points each open or closed halfspace trace can be realized by a rational halfspace, by moving the threshold slightly to remove ties and then approximating. Exhausting the countable lattice by finite sets gives pointwise convergence, hence convergence of all the probabilities involved.

The number of halfspace traces on $2m$ points is at most
$$
 T_m=\sum_{j=0}^{n+1}\binom{2m}j\le (2em/(n+1))^{n+1}.
$$
Indeed no $n+2$ points can be shattered, by an affine dependence giving two disjoint nonempty sets with intersecting convex hulls. The trace bound is the Sauer–Shelah inequality: discarding one point leaves the family of restrictions, plus a second count for the restrictions realized both with and without that point. The latter family has shattering dimension smaller by at least one, yielding the binomial sum by induction.

For a threshold $\xi$ with $m\xi^2\ge2$, the probability of some deviation above $\xi$ is at most twice the probability that the empirical proportions of one halfspace on the sample and an independent copy differ by more than $\xi/2$. In fact, conditional on the original sample, the copy is within $\xi/2$ of the true proportion for the first violating halfspace with probability at least $1/2$ by Chebyshev. Randomly swapping each of the $m$ pairs independently preserves the joint law. Conditional on the original $2m$ points, a fixed trace gives a difference which is $1/m$ times a sum of independent random signs with coefficients of absolute value at most one. Its tail beyond $\xi/2$ is at most $2e^{-m\xi^2/8}$. Thus the original failure probability is at most $4T_m e^{-m\xi^2/8}$.

Taking $\xi=10\sqrt{n\log(4em/n)/m}$ makes this exponentially small in $n$ even after a union bound over all $h+1$ layers. Reflection preserves the true laws and the class of halfspaces, so the signed empirical law has at most the same deviation before including zero. The atom added at zero costs at most $1/(2m+1)$ more. Taking differences of nested halfspaces proves (9) after enlarging the absolute constant. In particular
$$
 E_i\le C_1\sqrt{i+1}\,4^{-i}\quad(i<h),\qquad
 E_h=O(n^{-2}\sqrt{\log n}). \tag{10}
$$

## 6. Backward convolution and conclusion

Fix a realization satisfying both (6) and (9). For a unit dual direction $w$ as in Section 4 put
$$
 S_i=\left(\sum_{k=i}^h s_k^2\right)^{1/2},\qquad
 Q_i(w,t)=(\nu_i*\cdots*\nu_h)\{x:w\cdot x=t\}.
$$
Define nonnegative errors by
$$
 D_h=E_h,\qquad
 D_i=D_{i+1}+\frac{50}{S_{i+1}\sqrt n}\left(E_i+e^{-20n}\right)
 \quad(0\le i<h).
$$
We claim for every real $t$ that
$$
 Q_i(w,t)\le \frac{50}{S_i\sqrt n}\exp(-\pi t^2/S_i^2)+D_i . \tag{11}
$$
For $i=h$ this follows from (7) and the singleton case of (9). Given the next bound, use the convolution identity
$$
 Q_i(w,t)=\int Q_{i+1}(w,t-w\cdot x)\,d\nu_i(x).
$$
The error $D_{i+1}$ passes through unchanged. For the main term put $A=S_{i+1}\ge s_{i+1}=s_i/2$. Replacing $\nu_i$ by $\mu_i$ in the Gaussian bump costs at most $E_i$ **before multiplication by the height** $50/(A\sqrt n)$. Now (8) bounds the expected bump by
$$
 \frac A{S_i}e^{-\pi t^2/S_i^2}+e^{-20n},
$$
using $s_i\ge10^4$ and $S_i^2=A^2+s_i^2$. Multiplication by the height proves exactly (11), with no constant accumulating on the next main term.

Finally $S_{i+1}\ge\gamma\sqrt n\,2^{-i-1}$, so by (10)
$$
 D_0\le E_h+\frac{100}{\gamma n}
 \sum_{i<h}2^i(E_i+e^{-20n})=O(1/n),
$$
since $\sum_{i\ge0}\sqrt{i+1}\,2^{-i}<\infty$ and $2^h\le2\sqrt{\log n}$. Also $S_0\ge\gamma\sqrt n$. Thus $Q_0(w,t)\le C/n$ simultaneously in every dual direction and at every level. By Section 4 and (6), each affine hyperplane meets $P$ in at most $CN/n$ lattice points.

For large $n$ this is less than $N$, so $P$ is full-dimensional. Map $\Lambda$ linearly onto $\mathbb Z^n$ and $P$ onto $K$. This preserves lattice point counts and affine hyperplanes. By (6), $N^{1/n}\to1$, which gives the claimed linear lower bound.
