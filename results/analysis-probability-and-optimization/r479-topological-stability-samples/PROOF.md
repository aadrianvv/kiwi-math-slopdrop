# Topological stability in Fourier and fractional Sobolev spaces: two finite sample tests

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r479.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

Let $f\in C(\mathbb T)$ be complex-valued, $\mathbb T=\mathbb R/\mathbb Z$. Call $f$ **stable in $X$** if $f\circ h\in X$ for every homeomorphism $h$ of the circle. We consider
$$
\|g\|_{A_p}^p=\sum_{k\in\mathbb Z}|\widehat g(k)|^p,\qquad
\|g\|_{W_2^\lambda}^2=\sum_{k\in\mathbb Z}(1+|k|)^{2\lambda}|\widehat g(k)|^2
$$
for $1<p<2$ and $0<\lambda<1/2$, respectively. Use $\widehat g(k)=\int_0^1g(x)e^{-2\pi ikx}\,dx$.

**Problem.** [A. M. Olevskiĭ, Russian Math. Surveys 40:3 (1985), §6, item 2, p.218](https://www.mathnet.ru/links/34fd23744b0aa966c85e0e75a4b9fe9e/rm2650_eng.pdf#page=38) raises the stable-subclass question for $A_p$. [V. V. Lebedev, *On the topological stability of continuous functions in certain spaces related to Fourier series*, Izv. Math. 74:2 (2010), 347–378, pp.349–350](https://www.mathnet.ru/links/bd245f650ab35cb6d2cd68912078f30c/im2745_eng.pdf#page=4) ([journal record](https://www.mathnet.ru/eng/im2745)) asks for precise descriptions for both $A_p$ and $W_2^\lambda$ in the above ranges. He characterizes the weak $\ell^p$ version, gives sufficient and necessary bounds in terms of the quadratic variation modulus in Theorems 6 and 7 and settles several additional regimes.

Here are two exact descriptions using just ordered samples of $f$. In particular they require neither homeomorphisms nor Fourier coefficients in the tests. The first uses packing of finite sets, not a growth condition on a scalar modulus of variation. [The companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/topological-stability-samples/VARIATION.md) gives sharper necessary disjoint-increment bounds, exact sequence criteria for disjoint pulses, and examples showing why just the order of the quadratic variation modulus cannot characterize either class.

Use all samples
$$
v=(f(x_0),\ldots,f(x_{N-1})),\qquad
0\le x_0\le\cdots\le x_{N-1}\le1,\qquad N=2^J,\quad J\ge0.
$$
One may take just rational sample points throughout, by continuity of each finite test. Repetitions are allowed.

**Theorem 1 (signed cyclic packing).** Form the finite set
$$
S(v)=\left\{\left(\frac1N\sum_{j=0}^{N-1}\varepsilon_j v_{j+k\bmod N}\right)_{0\le k<N}:
\varepsilon_j\in\{-1,1\}\right\}.
$$
For $1\le l\le N$, let $e_l(v)$ be the largest possible minimum pairwise distance among $2^l$ members of $S(v)$, zero if there are too few members. Use root-mean-square distance
$\|u-w\|_{\rm rms}=(N^{-1}\sum_k|u_k-w_k|^2)^{1/2}$. Then
$$
f\text{ is stable in }A_p\quad\Longleftrightarrow\quad
\sup_v\sum_{l=1}^N e_l(v)^p<\infty.
\tag{1}
$$

**Theorem 2 (trimmed tree oscillations).** Repeatedly bisect the ordered list of indices into equal halves. For each resulting block $B$, including the whole list, let $d(B)$ be the smallest diameter of the values in $B$ after deleting at most $|B|/8$ entries, where $|B|$ is its number of indices. Write $\mathcal B_j$ for the $2^j$ blocks at depth $j$. Then
$$
f\text{ is stable in }W_2^\lambda\quad\Longleftrightarrow\quad
\sup_v\sum_{j=0}^J2^{-(1-2\lambda)j}
\sum_{B\in\mathcal B_j} d(B)^2<\infty.
\tag{2}
$$

## 1. From stability to ordered steps, with uniform constants

For either $X$ above, stability is equivalent to a **uniform** bound in $X$ for all finite step functions taking the successive values $f(x_0),\ldots,f(x_{n-1})$ in nondecreasing order of the parameters $x_i\in[0,1]$, with arbitrary positive successive cell lengths adding up to $1$. For sufficiency it is enough to check equal lengths $1/N$, $N$ a power of two. Indeed every increasing homeomorphism fixing $0$ then gives a uniform limit of such steps after composition with $f$. Both norms are lower semicontinuous under $L^1$ convergence by coefficientwise convergence. Rotating or reflecting the **domain** reduces arbitrary homeomorphisms to the case just considered.

For necessity use the group of increasing homeomorphisms of $[0,1]$, with complete metric the sum of the uniform distances between maps and between inverses (the two limits remain inverses). By Baire and lower semicontinuity the norm of $f\circ h$ is uniformly bounded by some $M$ on a neighborhood of one $h_0$. Subdivide $[0,1]$ into finitely many intervals $I$ so short that modifying $h_0$ freely on one $I$, preserving its endpoints and strict increasing continuity, stays in this neighborhood. This follows from smallness of both $|I|$ and $|h_0(I)|$. Take $|I|<1/4$.

For each $I$ we can realize in the $L^1$ closure every ordered step list with parameters in $h_0(I)$ placed on $I$, leaving $f\circ h_0$ outside. Indeed, approximate the nondecreasing step map into $h_0(I)$ by increasing piecewise linear homeomorphisms between the intervals: interpolate the jumps on arbitrarily short neighborhoods, match the endpoints, then mix in a vanishing positive fraction of the increasing affine map. Subtracting the limit with one constant parameter on $I$ and adding back that constant times $\mathbf1_I$ gives a uniform $X$ bound for these steps **zero outside $I$**. Interval indicators belong to both spaces by $O(1/|k|)$ Fourier decay.

For clarity this bound survives scaling $I$ to any length $\le1$, with a constant depending on $I$. Center $I$ at $0$ and write $G$ for such a step extended by zero to the real line. Take a smooth cutoff $\chi$ supported in $(-1/2,1/2)$, equal to one on $I$. For $c_k$ the periodic coefficients we have
$$
\widehat G_{\mathbb R}(\xi)=\sum_k c_k\widehat\chi_{\mathbb R}(\xi-k)
$$
by $L^2$ expansion. The coefficients of the dilate to length $a|I|$, $0<a\le1/|I|$, are $a\widehat G_{\mathbb R}(an)$. Put $(b,s)=(p,0)$ or $(2,\lambda)$. Rapid decrease, $(1+|n|)^s\le\max(1,a^{-s})(1+|k|)^s(1+|an-k|)^s$ and Hölder give
$$
\begin{aligned}
\sum_n(1+|n|)^{sb}|a\widehat G_{\mathbb R}(an)|^b
&\le C a^b\max(1,a^{-sb})
\sum_k(1+|k|)^{sb}|c_k|^b\sum_n(1+|an-k|)^{-2}\\
&\le C' a^b\max(1,a^{-sb})(1+a^{-1})\sum_k(1+|k|)^{sb}|c_k|^b.
\end{aligned}
$$
The factor is bounded since $b(1-s)>1$. Translation does not affect the norms. Group the desired ordered list into consecutive runs according to the finitely many $h_0(I)$, assigning shared endpoints consistently. Apply this dilation estimate to each nonempty run and add. This proves the uniform step assertion, in particular that pointwise stability implies uniformity over $h$.

## 2. Packing of the sign image

We prove (1). For a finite vector $v$, write
$$
c_r=\frac1N\sum_{k=0}^{N-1}v_ke^{-2\pi i rk/N},\qquad 0\le r<N .
$$
The periodic step function with successive values $v_k$ on equal cells has coefficient at $n$ equal to $c_{n\bmod N}$ times $e^{-\pi i n/N}\operatorname{sinc}(\pi n/N)$, where $\operatorname{sinc}(x)=\sin(x)/x$ at nonzero $x$ and $1$ at zero. In each residue class the sum of $p$-th powers of the absolute sinc factors is bounded above and below uniformly for $p>1$, by the nearest representative and the summable tails. Thus it suffices to prove
$$
\sum_{l=1}^N e_l(v)^p\asymp_p\sum_{r=0}^{N-1}|c_r|^p.
\tag{3}
$$

For a compact set $E$ in a finite-dimensional Euclidean space let $P(E,t)$ be the largest size of a subset with mutual distances $>t$ and $H(E,t)$ the least number of radius-$t$ balls covering it, with arbitrary centers. We have $P(E,2t)\le H(E,t)\le P(E,t)$. Define
$$
\mathcal E_p(E)=\int_0^\infty t^{p-1}\log H(E,t)\,dt.
$$
Replacing $H$ by $P$ changes this by a factor bounded in terms of $p$ only. For $S=S(v)$, $\lfloor\log_2 P(S,t)\rfloor=\#\{l:e_l(v)>t\}$, which is comparable to $\log P(S,t)$ including the zero case. Hence $\mathcal E_p(S)\asymp_p\sum_l e_l^p$.

Let $K$ be the image of $[-1,1]^N$ under the same linear map as $S$, with the same RMS metric. In fact $\mathcal E_p(S)\asymp_p\mathcal E_p(K)$. Inclusion gives one direction. For the other, every point of $K$ is a sum $\sum_{j\ge1}2^{-j}s_j$ with $s_j\in S$, by signed binary expansions in each coordinate. Cover $S$ at radii $c\,2^{j/2}t$, where $c>0$ is fixed with $c\sum_{j\ge1}2^{-j/2}\le1$. The weighted sums of cover centers then cover $K$ at radius $t$; all sufficiently late covers can be single balls. Consequently
$$
\log H(K,t)\le\sum_{j\ge1}\log H(S,c\,2^{j/2}t).
$$
Integration gives the assertion by geometric summability.

First take $v$ real and put $T_{kj}=v_{(k+j)\bmod N}/N$. In ordinary Euclidean distance we are studying $T([-1,1]^N/\sqrt N)$. The singular values of $T$ are $s_r=|c_r|$, by diagonalization by complex characters followed by the index reflection. The right singular subspace for any threshold $s_r>b$ has orthogonal projection with every diagonal entry equal to its dimension divided by $N$: it is spanned after complexification by the corresponding characters, closed under conjugation.

For the upper bound the scaled cube lies in the Euclidean unit ball, whose image is an ellipsoid with axes $s_r$. Drop the axes $\le t/2$, losing distance at most $t/2$. The remaining ellipsoid is covered by a maximal $t/2$-separated subset's $t/2$-balls. The disjoint $t/4$-balls about its centers lie in twice this ellipsoid, by the minimum remaining axis. Volume comparison gives
$$
\log H(K,t)\le\sum_{s_r>t/2}\log(8s_r/t).
$$
Integrating gives an upper bound $C_p\sum_r s_r^p$.

For the lower bound let $l=\#\{r:s_r>At\}$ with $A$ a sufficiently large absolute constant, and suppose $l>0$. In orthonormal coordinates of the corresponding right singular subspace the projection is an $l\times N$ matrix $U$ with orthonormal rows and all column norms $\sqrt{l/N}$. The volume of the projected scaled cube is
$$
(2/\sqrt N)^l\sum_{|I|=l}|\det U_I|
\ \ge\ (2/\sqrt l)^l.
\tag{4}
$$
Indeed the volume formula for a sum of segments follows by adding one segment at a time: the increment is the segment length times the volume of the orthogonal projection of the preceding sum onto the perpendicular hyperplane, by slicing. Inducting on dimension and the number of segments gives the determinant sum, including the lengths $2/\sqrt N$. By Cauchy–Binet the sum of squared minors is one, and by Hadamard each absolute minor is at most $(l/N)^{l/2}$. This proves (4).

Project $K$ onto the corresponding **left** singular subspace. By (4) its volume is at least $(2At/\sqrt l)^l$. The $l$-dimensional radius-$t$ ball has volume at most $(Ct/\sqrt l)^l$, for example by the Gaussian integral. Projection cannot increase covering numbers, so $\log H(K,t)\ge c l$ by choosing $A$ large. Integration yields the lower bound $c_p\sum_r s_r^p$.

For complex $v$, projection to either real or imaginary parts gives lower bounds by the corresponding real result. The upper bound follows by covering the two real images separately at half the radius. The sum of the two real $p$-power Fourier costs is comparable to $\sum |c_r|^p$, by the triangle inequality in both directions and the coefficient reflection under conjugation. This finishes (3) and proves Theorem 1.

## 3. Trimmed diameters and the Sobolev norm

For a periodic $g$ set
$$
D_\lambda(g)^2=\int_0^1 h^{-1-2\lambda}\|g(\cdot+h)-g\|_2^2\,dh
\asymp_\lambda \sum_{n\ne0}|n|^{2\lambda}|\widehat g(n)|^2 .
$$
The comparison follows by Parseval, integration of the individual nonnegative terms and the substitution $u=|n|h$; the integral of $u^{-1-2\lambda}\sin^2(\pi u)$ is finite and already positive on $[0,1]$.

Let $g$ be the step on $2^J$ equal cells from $v$. A block $B$ at depth $j$ corresponds to an interval $I$ of length $2^{-j}$. Write $g_I$ for its average. By Chebyshev, deleting at most an eighth of the entries leaves a set with squared diameter at most $C|I|^{-1}\int_I|g-g_I|^2$. Consequently
$$
\sum_{j=0}^J2^{-(1-2\lambda)j}\sum_{B\in\mathcal B_j}d(B)^2
\le C\sum_{j=0}^J 2^{(1+2\lambda)j}
\int_0^{2^{-j}}\|g(\cdot+h)-g\|_2^2\,dh
\le C_\lambda D_\lambda(g)^2 .
$$
The first step uses $\int_I|g-g_I|^2=(2|I|)^{-1}\int_{I^2}|g(x)-g(y)|^2\,dx\,dy$; the last is a geometric sum.

Conversely choose a minimizing retained set of indices for each $B$, and one representative value on it. Denote by $g_j$ the resulting step of representatives on blocks of depth $j$. Every parent retained set meets each child's retained set: the two deleted counts together are smaller than the size of the child. Hence the two representative values differ by at most the sum of their trimmed diameters. With $b_j=g_j-g_{j-1}$ for $1\le j\le J$, this gives
$$
\sum_{j=1}^J 2^{2\lambda j}\|b_j\|_2^2
\le C_\lambda\sum_{j=0}^J 2^{-(1-2\lambda)j}\sum_{B\in\mathcal B_j}d(B)^2 .
$$
Here $g_0$ is constant and $g_J=g$. Each step $b_j$ on equal length $2^{-j}$ cells satisfies
$$
\|b_j(\cdot+h)-b_j\|_2\le C\min(1,(2^j h)^{1/2})\|b_j\|_2
$$
by integrating over boundary strips when $h<2^{-j}$. Thus for $2^{-k-1}<h\le2^{-k}$, the number $2^{\lambda k}\|g(\cdot+h)-g\|_2$ is bounded by a convolution of the sequence $2^{\lambda j}\|b_j\|_2$ with a summable kernel: its factor at $k-j$ decays as $2^{-(1/2-\lambda)(k-j)}$ for $k\ge j$ and as $2^{-\lambda(j-k)}$ otherwise. Squaring, summing over $k$ and using the $\ell^1*\ell^2$ bound proves the reverse inequality for $D_\lambda(g)^2$. Since the means of the sampled steps are bounded by $\|f\|_\infty$, §1 proves Theorem 2.
