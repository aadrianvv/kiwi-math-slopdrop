# Sharp endpoint Nikolskii inequalities for complex exponential sums

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r447.md). This is not peer review or formal verification.

The maximum of a weighted monic norm on a polydisk is attained when all the roots in the weight coincide at one point of the circle. This gives an exact finite-grid inequality, and then the constant conjectured for the interval.

## 1. Statements and context

Let $n\ge1$. For arbitrary complex coefficients and exponents with $\operatorname{Re}\lambda_j\ge0$,
$$
 f(t)=\sum_{j=1}^n c_j e^{\lambda_j t}
 \quad\Longrightarrow\quad
 \boxed{\displaystyle |f(0)|\le n\left(\int_0^1 |f(t)|^2\,dt\right)^{1/2}.}
 \tag{1}
$$
For purely imaginary exponents, $|f(0)|$ may be replaced by $\max_{[0,1]} |f|$. Both constants are sharp for every $n$.

This is the stronger version of the question in T. Erdélyi, [*Inequalities for exponential sums*](https://arxiv.org/pdf/1602.02315#page=4), immediately after (1.7): the trigonometric class $\mathcal T_n$, possibly even all of $\mathcal E_n^+$, at least asymptotically. His (1.2), (1.4)–(1.5), Theorems 2.3, 2.6 and 4.1 describe the Kós and Denisov bounds, the matching lower bound and the already sharp nonnegative **real** exponent case. In particular the factor $\pi n/2$ in Theorem 2.3, used also in [*Optimal Extrapolation Bounds for Sparse Fourier Sums*, Lemma 2.2](https://arxiv.org/pdf/2607.10501#page=11), drops to $n$. The recent [McBee preprint abstract](https://hexagonmath.org/abs/2612.01750v1) describes integrated and rowwise leverage estimates up to constants; the target here is the exact endpoint.

**Finite-grid theorem.** Let $N\ge n$ be integers, $|u_j|\ge1$ and $s_k=\sum_{j=1}^n c_j u_j^k$. Then
$$
 \boxed{\displaystyle
 |s_0|^2\le
 \left(1-\frac{(N!)^2}{(N-n)!(N+n)!}\right)
 \sum_{k=0}^N |s_k|^2 .}
 \tag{2}
$$
The factor is the exact supremum even with distinct $u_j$ on the unit circle. Repetitions in a confluent version allow terms $p_j(k)u_j^k$ with total $\sum_j(\deg p_j+1)=n$. As a supremum over coefficients for fixed distinct nodes with prescribed multiplicities, the displayed factor is attained only for a single node of modulus one with multiplicity $n$. If $n>N$ the sharp factor is simply one, by interpolation.

## 2. A monic-norm extremum

Let $d\sigma$ denote normalized arclength on the unit circle. For
$$
 Q(z)=\prod_{j=1}^n(z-\alpha_j),\quad |\alpha_j|\le1,\qquad
 h_m(Q)=\min_{P\ \mathrm{monic},\ \deg P=m}\int |P Q|^2\,d\sigma
$$
we claim, for every $m\ge0$, that
$$
 H_m:=\max_Q h_m(Q)=\frac{m!(m+2n)!}{((m+n)!)^2},
 \tag{3}
$$
and the only maximizing $Q$ are $(z-\omega)^n$, $|\omega|=1$. The norm for coincident roots is classical; see e.g. the Erdős–Turán calculation recalled in [Totik's survey, p. 5](https://www.math.u-szeged.hu/pot/8Erdos.pdf#page=5). We give the full argument, including the comparison with arbitrary configurations.

Write $w=|Q|^2$, and $\langle P,R\rangle=\int P\overline R\,w\,d\sigma$. The unique minimizing polynomial $\Phi_m$ is orthogonal to all polynomials of degree less than $m$. These orthogonality equations have a positive definite Gram matrix, so $\Phi_m$ and $h_m$ vary smoothly in the root parameters, including collisions. In particular the maximum exists. All roots of $\Phi_m$ lie strictly inside the disk: fixing the other factors, the minimizing last root is the barycenter on the circle with density $w$ times the squared modulus of the other factors. This density is positive almost everywhere.

Abbreviate
$$
 h=h_m(Q),\quad V=z\Phi_m,\quad W=\Phi_m^*=z^m\overline{\Phi_m(1/\bar z)},
 \quad a=\Phi_{m+1}(0),\quad b=V/W .
$$
Then $W(0)=1$, and $b$ is a finite Blaschke product with no pole on the closed disk. Both $V,W$ are perpendicular to $z,\ldots,z^m$, and both have squared norm $h$. They are linearly independent by their constant terms, so
$$
 \Phi_{m+1}=V+aW,\quad
 \langle 1,W\rangle=h,\quad
 \langle z^{m+1},W\rangle=\langle V,W\rangle=-a h,\quad
 h_{m+1}(Q)=(1-|a|^2)h .
 \tag{4}
$$

We will prove
$$
 |a|\le \frac{n}{m+n+1}
 \quad\text{at every maximizer of }h_m.
 \tag{5}
$$
The stationarity qualification is important.

## 3. A Schur-function estimate for interior roots

Put $d\rho=|W|^2w\,d\sigma=|\Phi_m|^2w\,d\sigma$, a measure of mass $h$. For $|x|<1$ define
$$
 C(x)=\int\frac{z}{z-x}\,d\rho(z),\qquad
 L(x)=\frac{C(x)-h}{b(x)} .
$$
In fact $L$ is analytic on the disk, with
$$
 |L(x)|<|C(x)| .
 \tag{6}
$$
Indeed $\operatorname{Re} C(x)>h/2$ by the Poisson kernel, hence $(C-h)/C$ maps the disk into the disk. For every zero $\beta$ of $\Phi_m$ of multiplicity $d$, and $1\le r\le d$,
$$
 \int\frac{d\rho(z)}{(z-\beta)^r}
 =\left\langle \frac{\Phi_m(z)}{(z-\beta)^r},\Phi_m\right\rangle=0 .
$$
Thus $C(x)-h=x\int(z-x)^{-1}\,d\rho(z)$ has all the zeros of $b$, with multiplicity, including the extra one at zero. Dividing $(C-h)/C$ by $b$ therefore preserves the disk bound by the maximum principle (use circles of radius tending to one). It cannot be a unimodular constant: $C$ is a polynomial since $\rho$ has a trigonometric polynomial density, and on the circle $2\operatorname{Re}C-h=|WQ|^2$ by Fourier expansion, positive almost everywhere. This proves (6).

For any $|x|<1$ we have
$$
 \int \left(\frac{x}{z-x}-\frac{\bar x z}{1-\bar x z}\right)
 V\overline W\,w\,d\sigma
 = b(x)C(x)-ah-\overline{L(x)} .
 \tag{7}
$$
For the first term subtract $b(x)W$ from $V$: $x(V-b(x)W)/(z-x)$ is a polynomial of degree at most $m$ with constant term $b(x)$, giving $b(x)h$ against $W$, and the subtracted term restores $b(x)(C(x)-h)$. For the second term put $y=1/\bar x$ and first take $x\ne0$, $b(x)\ne0$. The multiplier is $z/(z-y)$, and $z(V-b(y)W)/(z-y)$ is monic of degree $m+1$ with zero constant, giving $-ah$ by (4). Also $b(y)=1/\overline{b(x)}$ and $\int z/(z-y)\,d\rho=-\overline{C(x)-h}$. The result extends to all interior $x$ by continuity.

## 4. Stationarity and the backward recurrence

Take a maximizer $Q$ for $h_m$. In differentiating the minimum with respect to one root, the variation of $\Phi_m$ contributes zero by orthogonality, since its leading coefficient is fixed. For a root $x=\alpha_j$ in the open disk, varying it in both real directions gives
$$
 \int \frac{d\rho(z)}{z-x}=0,\qquad C(x)=h .
$$
Consequently $b(x)L(x)=0$. Formula (7) is thus of the form $(d_j-a)h$ with $|d_j|<1$: at most one of $b(x)C(x)$ and $\overline{L(x)}$ is nonzero, and either has modulus less than $h$ by (6) and $|b(x)|<1$.

For a root $x=\alpha_j$ on the unit circle, put $K_x=(z+x)/(z-x)$. Angular differentiation gives
$$
 \int K_x\,d\rho=0,
$$
since the angular log derivative of $|z-x|^2$ with respect to $x$ is $-iK_x$. Apparent poles under these integrals are canceled by the weight. Now $K_x(V-b(x)W)$ is monic of degree $m+1$ with constant term $b(x)$; thus
$$
 \int K_x V\overline W\,w\,d\sigma=(b(x)-a)h.
$$
Here take $d_j=b(x)$, of modulus one.

With $D=z\,d/dz$, the contributions just computed are precisely those from
$$
 \frac{DQ}{Q}-\overline{\frac{DQ}{Q}}
 =\sum_{j=1}^n\left(\frac{\alpha_j}{z-\alpha_j}-
                    \frac{\bar\alpha_j z}{1-\bar\alpha_j z}\right),
$$
since for unit $x$ the summand is $K_x$. Self-adjointness of $D$ on polynomials for **unweighted** circle measure, applied to $VQ,WQ$, gives
$$
 \sum_{j=1}^n(d_j-a)h
 =\langle V,DW\rangle-\langle DV,W\rangle
 =(m+1)ah
$$
by (4). This proves (5), with strict inequality when any root is interior.

It follows that
$$
 H_{m+1}\ \ge\ h_{m+1}(Q)\ \ge\
 \left(1-\frac{n^2}{(m+n+1)^2}\right)H_m .
 \tag{8}
$$
We have $H_m\to1$. Indeed $h_m\ge1$ by the leading coefficient. By reversing the monic polynomial, $h_m$ is also the minimum over polynomials of degree at most $m$ and constant term one, with the same weight. On the circle $|Q|=|Q^*|$ where $Q^*=\prod_j(1-\bar\alpha_j z)$. For fixed $0<r<1$, take Taylor truncations of $1/Q^*(rz)$, which converge uniformly on the circle uniformly in all configurations (coefficients bounded by $\binom{n+k-1}{k}r^k$). Each factor of $Q^*(z)/Q^*(rz)$ has modulus at most $2/(1+r)$, by maximizing $|(1-u)/(1-ru)|$ on the unit disk. Hence $\limsup H_m\le(2/(1+r))^{2n}$, as required by taking $r\uparrow1$.

Iterating (8) backward yields
$$
 H_m\le\prod_{\ell=m+1}^\infty\frac{(\ell+n)^2}{\ell(\ell+2n)}
      =\frac{m!(m+2n)!}{((m+n)!)^2}.
$$
If all roots coincide at one unit point, all angular derivatives vanish by symmetry and invariance under common rotation. The same calculation then gives equality in (5) for this $Q$ at every $m$, hence the claimed value follows from (4) and $h_m\to1$. Conversely equality at $m$ requires equality throughout (8), so all roots are on the circle, all $b(\alpha_j)$ agree, and $Q$ also maximizes $h_{m+1}$. At the next degree the corresponding function is, by (4),
$$
 b_{\rm next}(z)=z\,\frac{b(z)+a}{1+\bar a b(z)} .
$$
Its values at the roots must agree too, forcing the roots to coincide since $|a|<1$. This completes (3).

## 5. Projection and passage to the interval

Use the ordinary coefficient inner product, linear in the first slot, on polynomials $P(z)=\sum_{k=0}^N P_k z^k$, i.e. circle $L^2(d\sigma)$ by Parseval. The space of sequences $(s_0,\ldots,s_N)$ with fixed nodes has orthogonal complement
$$
 P(z)=A(z)R(z),\qquad A(z)=\prod_{j=1}^n(1-z/\bar u_j),\qquad
 \deg R\le m=N-n .
$$
Indeed orthogonality means $P(\bar u_j)=0$ for distinct simple nodes, and for a node of multiplicity $d$ orthogonality to $k^\ell u_j^k$, $0\le\ell<d$, means $D^\ell P(\bar u_j)=0$, equivalently a zero of order at least $d$. Ordinary repeated nodes can be included in this larger confluent space.

The squared norm of the projection of the constant polynomial $1$ onto the complement is therefore
$$
 \sup_{R\ne0}\frac{|R(0)|^2}{\int |AR|^2\,d\sigma}=\frac1{h_m(Q)},
 \qquad Q(z)=\prod_{j=1}^n(z-1/u_j),
$$
since $|A|=|Q|$ on the circle and reversing $R$ interchanges the two minimum problems. The projection onto the original space has squared norm $1-1/h_m(Q)$, exactly the optimal coefficient in (2) for fixed nodes. Apply (3). The equality characterization holds by (3), and distinct unit nodes can approach the maximizing configuration by continuity of $h_m$. For $n>N$ ordinary distinct unit nodes can span the entire sequence space by the Vandermonde determinant.

Finally take $u_j=\exp(\lambda_j/N)$ so $s_k=f(k/N)$. The factor in (2) is
$$
 1-\prod_{j=0}^{n-1}\frac{N-j}{N+j+1}=\frac{n^2}{N}+O_n(N^{-2}).
$$
Riemann sums give (1); the same reasoning covers confluent exponentials $p_j(t)e^{\lambda_j t}$ with multiplicities counted as above. For imaginary exponents apply (1) after rescaling both subintervals cut out by any evaluation point, reversing the left subinterval; adding the squared inequalities multiplied by the respective lengths gives the supremum bound.

For sharpness, on polynomials of degree less than $n$ the squared norm of evaluation at zero in $L^2[0,1]$ is $\sum_{j=0}^{n-1}(2j+1)=n^2$, by the orthonormal basis of shifted Legendre polynomials. Every such polynomial $p(t)$ is the uniform limit of $p((e^{i\varepsilon t}-1)/(i\varepsilon))$, sums with at most $n$ imaginary exponents. This proves sharpness even in the trigonometric class.
