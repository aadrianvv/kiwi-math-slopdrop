# The Strebel sign functional on the area Bergman space

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

[Hayman–Lingham, *Research Problems in Function Theory*, Problem 8.9](https://arxiv.org/pdf/1809.07200#page=192), attributed to K. Strebel and communicated by M. Ortel, asks to determine the norm
$$
 \mathcal N=\sup_{f\in A^1(\mathbb D),\ f\ne0}
 \frac{\left|\int_{\mathbb D} f(z)\operatorname{sgn}(\Re z)\,dA(z)\right|}
      {\int_{\mathbb D}|f(z)|\,dA(z)} .
$$
We use ordinary area $dA$; its normalization cancels. The strict inequality $\mathcal N<1$ and attainment of the supremum are classical, as recorded in the problem and its update, including the work of [Reich](https://www.acadsci.fi/mathematica/Vol02/vol02pp429-445.pdf), Reich–Strebel and [Harrington–Ortel](https://doi.org/10.1090/S0002-9947-1976-0409828-6). The proposed calculation concerns the value and an explicit description of the extremal. Overlap with the full 1976 Harrington–Ortel articles remains unresolved; see the bibliographic note below.

## 1. Answer

Put $a=3/4$, and define the positive numbers
$$
 m_{jk}=\frac{\sqrt{(j+a)(k+a)}}{(j+k+1/2)(j+k+3/2)}
 \quad(j,k\ge0),\qquad b_j=m_{j0}\quad (j\ge1).
$$
Define $c_0=\sum_{j\ge1} b_j^2$ and for $s\ge1$
$$
 c_s=\sum_{j_0,\ldots,j_s\ge1}
 b_{j_0}m_{j_0j_1}\cdots m_{j_{s-1}j_s} b_{j_s}.
$$

**Theorem.** The answer is
$$
 \boxed{\mathcal N=2\lambda/\pi,\qquad
 \lambda=1+\sum_{s=0}^\infty\frac{c_s}{\lambda^{s+1}},\qquad \lambda>1.} \tag{1}
$$
The scalar equation has exactly one such root, with $0<c_s\le c_0$; in particular the series converges geometrically there. The following enclosure is certified in §§5–6:
$$
 0.79106915772449275 <\mathcal N< 0.79106915772449276.
$$
For the extremal, write $T=(m_{jk})_{j,k\ge1}$, $\xi_0=1$ and $(\xi_j)_{j\ge1}=(\lambda-T)^{-1}b$. Up to nonzero scalar multiples, the unique extremal is
$$
 f_*(z)=z H(-z^2)^2,\qquad H(w)=\sum_{j\ge0}\sqrt{j+a}\,\xi_j w^j .
$$
The square is a conclusion, not an assumption about $A^1$ functions. In particular $H$ is bounded away from zero in the disk.

## 2. A positive functional on a radius

The odd projection $f(z)\mapsto(f(z)-f(-z))/2$ preserves the numerator functional and contracts the norm. Write an odd function as $f(z)=z h(-z^2)$. Set
$$
 d\mu(w)=\pi^{-1}|w|^{-1/2}dA(w),\qquad
 d\nu(y)=y^{-1/2}(1-y)\,dy\quad(0<y<1).
$$
Change of variables gives $\int_{\mathbb D}|f|\,dA=(\pi/2)\int |h|\,d\mu$. For polynomial $h$,
$$
 \int_{\mathbb D} f(z)\operatorname{sgn}(\Re z)\,dA(z)=\int_0^1 h(y)\,d\nu(y). \tag{2}
$$
Indeed for $h(w)=w^n$ the angular integral for $(-1)^n z^{2n+1}$ at unit radius is $4/(2n+1)$, and the radial factor is $1/(2n+3)$. Their product equals the indicated moment of $\nu$.

The same identity holds for analytic $h\in L^1(\mu)$. For clarity, restriction to the radius maps this space boundedly into $L^1(\nu)$. On $[0,1/2]$ use local mean values. For larger $y$, average $|h|$ on the disk of radius $(1-y)/2$ about $y$, using subharmonicity. After multiplying by $d\nu$ and interchanging integrals the weight at $w$ is at most
$$
 C\int_{\{|w-y|<(1-y)/2,\ y>1/2\}}\frac{dy}{1-y}\le C',
$$
since $1-y$ is then comparable to $1-|w|$. Polynomials are dense for the area norm by radial dilation, using monotonicity of integral means to control outer annuli, followed by Taylor approximation. This proves (2) by continuity.

## 3. The Hilbert-space calculation

Let $\mathcal H$ be the analytic subspace of $L^2(\mu)$ and let $R:\mathcal H\to L^2(\nu)$ be restriction; its boundedness follows from the same estimate applied to the subharmonic function $|h|^2$. An orthonormal basis is $\sqrt{j+a}\,w^j$, $j\ge0$. By (2) or the moments of $\nu$, $M=R^*R$ has matrix $(m_{jk})$.

Its compression $T$ to indices $\ge1$ is a positive contraction. In fact, for $u_k=(k+a)^{-1/2}$,
$$
 \sum_{k\ge1}m_{jk}u_k
 =\sqrt{j+a}\sum_{k\ge1}
 \left(\frac1{j+k+1/2}-\frac1{j+k+3/2}\right)
 =\frac{\sqrt{j+a}}{j+3/2}\le u_j .
$$
Use the symmetric Schur test. Since $m_{00}=1$, the Schur complement for $\lambda-M$ at $\lambda>1$ reduces invertibility to nonvanishing of
$$
 \lambda-1-\langle (\lambda-T)^{-1}b,b\rangle .
$$
The Neumann series gives exactly (1), with $c_s=\langle T^s b,b\rangle\in(0,c_0]$ by entrywise positivity and the contraction estimate. The displayed expression is strictly increasing from a negative value or negative limit at $1$ to positive infinity. Thus the entire spectrum above $1$ consists of the simple eigenvalue $\lambda$ of (1). Its eigenvector in the stated normalization is $\xi$, with every coordinate positive. In particular $R^*RH=\lambda H$.

## 4. Why the square solves the full $A^1$ problem

Evaluation of the eigenvector equation gives
$$
 \lambda H(w)=\int_0^1 k(wy)H(y)\,d\nu(y),\qquad
 k(t)=\sum_{j\ge0}(j+a)t^j=\frac1{(1-t)^2}-\frac1{4(1-t)}. \tag{3}
$$
Here $H(y)\ge H(0)>0$, and $H\in L^1(\nu)$ by Cauchy–Schwarz. We claim $\inf_{\mathbb D}|H|>0$.

Write $Q=1/(1-wy)=A+iB$, so $A>1/2$ and $\Im k(wy)=(2A-1/4)B$ has the sign of $\Im w$ for $y>0$. For real $w$ we have $k(wy)>0$. This rules out zeros even on the closed disk away from $1$, using the continuous extension of (3) there. It remains to give a uniform estimate near $1$.

Let $d=|1-w|<1/4$. If $|\Im w|<d/4$ then $1-\Re w\ge\sqrt{15}d/4$ and $|B|\le A/\sqrt{15}$ for every $y$. Thus $\Re k(wy)\ge (14/15)A^2-A/4$ is uniformly positive. Otherwise restrict to $1-2d\le y\le1-d$. There $|1-wy|\le3d$, $1-y\Re w\ge d$ and $y|\Im w|\ge d/8$, so $A,|B|\gtrsim1/d$. This interval has $\nu$-mass at least a constant times $d^2$, and the imaginary parts in (3) have one sign. Hence $|\Im H(w)|$ is uniformly bounded below in this case. This proves the claim.

Now for **every** polynomial $p$, $p/H$ is bounded analytic. Test the eigenvector equation with $p/H$, using that $H$ is real on the radius:
$$
 \int_0^1 p\,d\nu=\lambda\int_{\mathbb D} p\,\frac{\overline H}{H}\,d\mu.
$$
By §2 this extends to all analytic $L^1(\mu)$ functions. The phase on the right has modulus one, yielding the desired upper bound, and taking $p=H^2$ in the extended identity attains it. The norm factors in §2 now give (1). For uniqueness, rotate and normalize any two extremals so their functional values are both the positive norm. Equality in the triangle inequality for their average forces their ratio to be nonnegative real almost everywhere, hence constant by analyticity. This also excludes additional nonodd extremals.

## 5. An exponentially localized kernel for certification

To evaluate (1) without an uncontrolled finite section of a Hilbert matrix, transfer $RR^*$ to the even functions of $L^2(\mathbb R)$. First $g(y)\mapsto g(s^2)$ identifies $L^2(\nu)$ with the even subspace for $(1-s^2)\,ds$ on $(-1,1)$. The kernel $k(t^2 s^2)$ in (3) is the even part in $s$ of
$$
 \frac{1}{2(1-ts)^2}+\frac{1}{4(1-ts)}.
$$
This follows by expansion, so the latter kernel works on even functions. Then $t=\tanh x$ with multiplication by $\operatorname{sech}^2 x$ gives a unitary change to Lebesgue measure. We obtain
$$
 K(x,y)=\frac12\operatorname{sech}^2(x-y)
 +\frac14\operatorname{sech} x\,\operatorname{sech} y\,
              \operatorname{sech}(x-y). \tag{4}
$$
The identities follow first on inputs supported away from the endpoints and then by boundedness. The nonzero spectra of $RR^*$ and $R^*R$ agree. Thus on the **even** subspace the only spectrum of the self-adjoint operator $K$ above one is $\lambda$. We will use the elementary estimate
$$
 |K(x,y+iv)|\le \sec^2(v)\operatorname{sech}^2(x-y)
 \qquad(x,y\in\mathbb R,\ |v|<\pi/2).
 \tag{5}
$$
Indeed $|\operatorname{sech}(y+iv)|\le\sec(v)\operatorname{sech} y$ and $\cosh(x-y)\le 2\cosh x\cosh y$.

Take $q=7/6$, $h=\log q$, $N=450$, $D=10^{36}$. The companion Python replay constructs an even nonnegative vector $u_j=v_{|j|}/D$ on $|j|\le N$, extended by zero, and a rational number $\alpha$. The following are the finite certificate conditions, not assumptions about convergence of an iterative eigenvalue solver:
$$
 u_0=1,\quad \sum_j u_j<30,\quad
 \sum_{|j|\le N}u_j q^{-2(N-j)}<10^{-20},
 \qquad h\alpha>1.24 ,
 \tag{6}
$$
$$
 \sum_{|i|\le N}\left|\sum_j K(ih,jh)u_j-\alpha u_i\right|<2\cdot10^{-22}.
 \tag{7}
$$

Define the even function $V(x)=h\sum_j K(x,jh)u_j$, and $\lambda_0=h\alpha$. Positivity and the first term of (4) give $\|V\|_2\ge h/\sqrt 3>0.075$. Since $0.15<h<0.155$, (6) and (7) imply
$$
 \sum_{i\in\mathbb Z}|V(ih)-\lambda_0 u_i|<4\cdot10^{-20}.
 \tag{8}
$$
Indeed the finite part is bounded by $2h\cdot10^{-22}$. By (5), $K(ih,jh)\le4q^{-2|i-j|}$, so the two exterior tails sum to at most $8h\cdot10^{-20}/(q^2-1)$.

For completeness we bound the error of the infinite trapezoidal sum. With $d=4/3$, the function $g_x(y)=K(x,y)V(y)$ is analytic and decays exponentially in the closed strip $|\Im y|\le d$ for each fixed real $x$. Its periodization of period $h$ has Fourier coefficients $h^{-1}\int_{\mathbb R}g_x(y)e^{-2\pi i n y/h}\,dy$. Shifting the contour to $\Im y=-\operatorname{sgn}(n)d$ for $n\ne0$ gives exponential convergence of the Fourier series, and evaluating at zero yields
$$
 \left|\int_{\mathbb R}g_x(y)\,dy-h\sum_{n\in\mathbb Z}g_x(nh)\right|
 \le\frac{\sum_{\pm}\int_{\mathbb R}|g_x(y\pm i d)|\,dy}
 {\exp(2\pi d/h)-1}.
$$
By (5), $\|K(\cdot,y\pm id)\|_2\le 2\sec^2 d$ and $\int |V(y\pm id)|\,dy\le2h\sec^2 d\sum_j u_j$. Minkowski's inequality therefore bounds the $L^2(dx)$ error by
$$
 \frac{8h\sec^4 d\sum_j u_j}{\exp(2\pi d/h)-1}<1.2\cdot10^{-19}.
$$
Here $\cos(4/3)>1/5$ by the alternating series through degree six, $2\pi d/h>54$ by $\pi>3.14$, and $(2.71)^{54}>2\cdot10^{23}$.

By (8) and $\|K(\cdot,y)\|_2\le2$, replacing $V(ih)$ in the trapezoidal sum by $\lambda_0u_i$ costs at most $2h\cdot4\cdot10^{-20}$ in $L^2$. The resulting sum is exactly $\lambda_0 V$. Thus
$$
 \frac{\|(K-\lambda_0)V\|_2}{\|V\|_2}<5\cdot10^{-18}.
$$
The spectral theorem on the even subspace and (6) prove $|\lambda-\lambda_0|<5\cdot10^{-18}$.

## 6. Integer replay

Run `python3 strebel-certificate.py` from this directory, with assertions enabled. All tests use integer arithmetic or rational arithmetic from the standard library. Specifically:

* The script forms $t_k=\lfloor D\operatorname{sech}(kh)\rfloor$ using $\operatorname{sech}(kh)=2\cdot42^k/(36^k+49^k)$. Its integer weights divided by $D$ approximate (4) at the grid points with error at most $3/D$: the quadratic term loses at most $1/D$, the product term at most $3/(4D)$, and the last floor at most $1/D$.
* Folding the two columns at $\pm j$ for $j>0$ gives the matrix $W$. The initial vector and 260 iterations merely specify the finite candidate. With $y=Wv$ at the end, $\alpha=y_0/D^2$. The integer residual test bounds the sum in (7) with rounded kernel by $10^{-22}$, since $2\sum_{i=0}^N |D y_i-y_0v_i|/D^3$ overcounts at most the center. The error from restoring the kernel is at most $(2N+1)30\cdot3/D<10^{-22}$.
* The remaining checks give (6) and enclose $2\lambda/\pi$ using $h=2\operatorname{arctanh}(1/13)$ with a geometric series remainder, and Machin's formula $\pi=16\arctan(1/5)-4\arctan(1/239)$ with alternating series remainders.

The numerical certificate is separate from the exact scalar equation and the extremal characterization in §§1–4.

### Bibliographic scope

The cited problem's update identifies [Harrington–Ortel, *The dilatation of an extremal quasi-conformal mapping*, Duke Math. J. 43 (1976), 533–544](https://doi.org/10.1215/S0012-7094-76-04343-X) as [378] and [Harrington–Ortel, *Two extremal problems*, Trans. Amer. Math. Soc. 221 (1976), 159–167](https://doi.org/10.1090/S0002-9947-1976-0409828-6) as [379]. We rely on the problem list's account of the earlier strict bound and attainment, not on a direct full-text comparison with those two articles. Accordingly no claim of exhaustive priority is made.
