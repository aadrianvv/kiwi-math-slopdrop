# Sharp exponent phases for radial Toeplitz operators at one fixed Bergman measure

Research draft, 18 December 2026. Proposed proof, not externally refereed.

## 1. Results and scope

All spaces below use the **same unweighted area measure** on the disk. Toeplitz operators with integrable symbols are defined on polynomials by the usual Bergman integral, and boundedness/compactness means extension from those polynomials.

**Theorem.** For each \(\beta\ge0\) there is a real radial symbol \(a_\beta\in\bigcap_{1\le q<\infty}L^q(\mathbb D)\) such that for \(1\le p<\infty\),
\[
 \begin{aligned}
 T_{a_\beta}\text{ is bounded on } A^p
    &\quad\Longleftrightarrow\quad |1/p-1/2|\le\beta,\\
 T_{a_\beta}\text{ is compact on } A^p
    &\quad\Longleftrightarrow\quad |1/p-1/2|<\beta .
 \end{aligned}
 \tag{1}
\]
There is also a single real radial symbol of this integrability class such that \(T_a\) is positive and compact on \(A^2\), but unbounded on every \(A^p\) with \(1\le p<\infty,\ p\ne2\). Adding the constant symbol one then makes a positive invertible Hilbert-space example, still unbounded on every other \(A^p\).

This is a sharp obstruction to transferring the Hilbert conclusion in [Perälä–Taskinen–Virtanen, Problem 2](https://www.mv.helsinki.fi/home/taskinen/toeplitz1/2010-06-16-ToeplitzProblems.pdf#page=15), not a claim that its abstract characterization was unproved. [Lusky–Taskinen, Studia Math. 204 (2011), Theorems 1.1 and 3.2](https://www.mv.helsinki.fi/home/taskinen/toeplitz1/lutatoep.pdf#page=2) already gives the reflexive block-multiplier characterization and shows that boundedness on any \(A^p\) implies boundedness on \(A^2\). [Grudsky–Karapetyants–Vasilevski, JOT 49 (2003)](https://jot.theta.ro/jot/archive/2003-049-002/2003-049-002-007.pdf#page=1) obtains different behavior when changing the weight at Hilbert exponent two; the measure is not changed in (1). [Karapetyants–Taskinen (2022)](https://doi.org/10.1007/s11785-022-01294-9) gives further symbol conditions in general analytic function spaces. Targeted searches did not locate the fixed-measure separation or the exponent phase diagrams above.

## 2. A real radial symbol with prescribed chirped moments

Set \(F(s)=s\log(e+s)\). Use either of the two real-positive damping functions
\[
 B_\beta(s)=(\log(e+s))^{-\beta},
 \qquad
 B_*(s)=1/\log(e+\log(e+s)).
\]
For \(\operatorname{Re}\zeta>0\), put \(s=\log(\zeta+1)\) and
\[
 G(\zeta)=\frac{B(s)\,[2+\cos F(s)]}{\zeta+1},
 \tag{2}
\]
with principal branches. Here \(\operatorname{Re}s\ge0\), \(|\operatorname{Im}s|<\pi/2\), and both damping functions are bounded on that half-strip. Writing \(s=u+iv\), one has
\[
 |\operatorname{Im}F(s)|\le |v|\log|e+s|+u|\arg(e+s)|
             \le C+C\log(e+u),
\]
since \(u|\arg(e+s)|\le |v|\). Thus, uniformly for \(\operatorname{Re}\zeta\ge0\), for each \(\varepsilon>0\),
\[
 |G(\zeta)|\le C_\varepsilon|\zeta+1|^{-1+\varepsilon}.
 \tag{3}
\]
In particular \(G\in H^2(\mathbb C_+)\), with boundary function in every \(L^{q'}(\mathbb R)\), \(1<q'\le2\). The classical half-plane \(H^2\) Paley–Wiener theorem realizes \(G(\zeta)=\int_0^\infty e^{-\zeta t}g(t)\,dt\), \(g\in L^2(0,\infty)\). Equation (3) and inverse Hausdorff–Young give \(g\in L^q(0,\infty)\) for every \(2\le q<\infty\), since the boundary Fourier transform of the zero extension of \(g\) is \(G(iy)\). Conjugate symmetry of (2) gives real \(g\).

Define \(a(r)=g(-\log r^2)\). By \(2r\,dr=e^{-t}(-dt)\) under the reversed bounds, this is in every stated \(L^q(dA)\) (the \(q<2\) cases follow from finite area). The radial moment calculation on polynomials gives \(T_a z^n=b_n z^n\), with
\[
 b_n=(n+1)G(n+1)
    =\frac{n+1}{n+2}B(\log(n+2))\,[2+\cos F(\log(n+2))].
 \tag{4}
\]
All these eigenvalues are positive. In the \(B_*\) case, they tend to zero, hence give positive compactness on \(A^2\).

## 3. Upper bounds on dyadic blocks

For large dyadic \(N\) set \(L=\log N\), \(\lambda=F'(L)=\log(e+L)+L/(e+L)\). Thus \(\lambda\asymp\log\log N\). Fix a smooth cutoff \(\psi\) supported in \((1/4,4)\), equal to one on \([1/2,2]\). Let \(K_N(\theta)=\sum_n \psi(n/N)b_n e^{in\theta}\). Uniformly on the support, the coefficients have size \(O(B(L))\), and their adjacent differences are \(O(B(L)\lambda/N)\) by differentiating their continuous version in \(n/N\). Indeed \(B(L+\log(x+2/N))/B(L)\to1\) smoothly on compact positive \(x\)-intervals, and \(F'(L+\log(x+2/N))=O(\lambda)\). Parseval, applied to the kernel and its first difference, gives
\[
 \|K_N\|_2\le C\sqrt N B(L),\qquad
 \|(e^{i\theta}-1)K_N\|_2\le C N^{-1/2}\lambda B(L).
\]
On \(-\pi\le\theta\le\pi\), apply Cauchy–Schwarz with weight \(1+(N\theta/\lambda)^2\). The inverse weight has integral \(O(\lambda/N)\), and multiplication by \(\theta\) is controlled in modulus by \(|e^{i\theta}-1|\). Hence
\[
 \|K_N\|_1\le C B(L)\sqrt\lambda .
\]
The \(L^2\)-multiplier norm is at most \(CB(L)\), and the \(L^1\)- and \(L^\infty\)-convolution norms are bounded by \(\|K_N\|_1\). Interpolation gives on \(L^p(\mathbb T)\), \(1\le p<\infty\), the bound \(C_p B(L)\lambda^{|1/p-1/2|}\).

For clarity the transfer to the *area* Bergman norm can be seen directly. Take a smooth dyadic partition of unity in the nonnegative frequencies, with \(W_k\) supported in \([2^{k-1},2^{k+1}]\) for \(k\ge1\) and one extra low block. For polynomials,
\[
 \|f\|_{A^p}^p\asymp_p
     \sum_{k\ge0}2^{-k}\|W_k f\|_{L^p(\mathbb T)}^p .
 \tag{5}
\]
In one direction, reconstruct \(W_k f\) from \(f(e^{-1/2^k}e^{i\theta})\) with the smooth localized convolution kernel whose \(n\)-th coefficient is the cutoff times \(e^{n/2^k}\). The kernel has uniformly bounded \(L^1\) norm by two finite differences, or the weighted Parseval argument just used with \(\lambda=1\). Monotonicity of analytic radial integral means, followed by integration between \(e^{-1/2^k}\) and \(e^{-1/2^{k+1}}\), gives that the right side of (5) is bounded by the left. In the other direction, the radial \(L^p\) norm of the \(k\)-th block is at most \(r^{2^{k-1}}\|W_k f\|_p\) for \(k\ge1\), by factoring the lowest power and using radial contraction. In the \(j\)-th radial annulus the resulting sum, multiplied by \(2^{-j/p}\), is controlled by convolution of \(2^{-k/p}\|W_k f\|_p\) with the summable sequence \(2^{(k-j)/p}e^{-c2^{k-j}}\). Young’s inequality proves the other direction, with the low block and interior disk controlled the same way without a high frequency factor.

Now \(W_kT_a f=K_{2^k}*W_k f\) by the cutoff choice. Equation (5) proves boundedness whenever \(B(\log N)\lambda^{|1/p-1/2|}\) stays bounded. It proves compactness if this expression tends to zero: smoothly truncate the multiplier in frequency and apply the same block bound to the tail, noting that the auxiliary truncation only changes its derivatives by fixed constants in a bounded number of transition blocks. Every truncation has finite rank and polynomials are dense.

## 4. Matching packet lower bound and the endpoints

Let \(P_N(z)=\sum_n\chi(n/N)z^n\), where \(\chi\ge0\) is smooth and supported in \((1,2)\), and strictly positive on a closed subinterval of that range. By finite differences, for \(z=e^{-s/N+i\theta}\), \(s\ge0,\ -\pi\le\theta\le\pi\),
\[
 |P_N(z)|\le C_m N (1+s)^m e^{-s}(1+N|\theta|)^{-m}.
\]
Indeed the \(m\)-th coefficient difference has \(\ell^1\) norm \(O(N^{1-m}(1+s)^m e^{-s})\) by differentiating \(\chi(x)e^{-sx}\); combine the resulting \(|1-e^{i\theta}|^{-m}\) bound with the trivial sum. The polar area change \(r=e^{-s/N}\) and angular integration give
\[
 \|P_N\|_{A^p}\le C_p N^{1-2/p}.
 \tag{6}
\]

For the output, take \(0\le s\le1\) and \(\theta=-\lambda v/N\), with \(v\) in a fixed nondegenerate closed subinterval of positive numbers for which \(x_v=1/v\) lies in the interior of the interval of positivity of \(\chi\). Write \(x=n/N\). Uniformly on the support, with any fixed finite number of derivatives,
\[
 F(L+\log(x+2/N))
   =F(L)+\lambda\log x+O(1/L+\lambda/N).
\]
This follows from \(F''(L+O(1))=O(1/L)\) and the corresponding bounds on higher derivatives. After dividing the output sum by \(N B(L)\), each of its three exponential terms is its corresponding integral with error \(O(\lambda/N)\): the Riemann-sum bound follows from an \(L^1\) bound \(O(\lambda)\) for the \(x\) derivative. The smooth amplitudes have uniformly bounded derivatives and, up to the fixed factor \(2\) or \(1/2\), converge in \(C^1\) to \(\chi(x)e^{-sx}\). The factors \(e^{\pm iF(L)}\) can be kept outside the integrals.

The positive-phase integral has phase \(\log x-vx\), with unique nondegenerate critical point \(x_v\) and second derivative \(-1/x_v^2\). Uniform stationary phase gives a term of magnitude at least \(c\lambda^{-1/2}\) and error \(O(\lambda^{-1})\). To see uniformity, take a cutoff in a fixed neighborhood of the moving critical point, change variables there by the signed square root of twice the phase drop, and write the resulting amplitude as its value at zero times a fixed cutoff plus a smooth term divisible by the new coordinate. The latter is \(O(\lambda^{-1})\) by one integration by parts against the quadratic oscillation; the leading cutoff integral differs from the Fresnel integral by \(O(\lambda^{-1})\). The other two phases \(-vx\) and \(-\log x-vx\) are uniformly nonstationary, so their integrals are also \(O(\lambda^{-1})\). Thus for all these \(s,v\) and sufficiently large \(N\),
\[
 |T_aP_N(e^{-s/N-i\lambda v/N})|
       \ge c N B(L)\lambda^{-1/2}.
\]
The test region has area comparable to \(\lambda/N^2\), since the radial width is comparable to \(1/N\) and the angular width to \(\lambda/N\). In particular
\[
 \|T_aP_N\|_{A^p}\ge c_p\,N^{1-2/p}B(L)\lambda^{1/p-1/2}.
 \tag{7}
\]

For \(1\le p<2\), (6)–(7) rule out boundedness if the last factor \(B(L)\lambda^{1/p-1/2}\) is unbounded. If it is bounded below away from zero, compactness fails on the bounded sequence \(N^{2/p-1}P_N\): the images tend locally uniformly to zero by their high frequency support and bounded coefficients, while their norms stay positive. For \(2<p<\infty\) use the usual area-pairing duality between \(A^p\) and \(A^{p/(p-1)}\); the adjoint on polynomials has the same real diagonal coefficients. Boundedness and compactness transfer to the dual exponent and are therefore subject to the same lower obstructions. At \(p=2\) read compactness and boundedness directly from (4).

Finally \(B_\beta(L)\asymp\lambda^{-\beta}\). The upper and lower conditions give (1), including the bounded but noncompact border (for \(\beta=0,\ p=2\), use that \(b_n\) stays away from zero). For \(B_*\), \(B_*(L)\asymp1/\log\lambda\), giving a compact Hilbert operator and unboundedness on every other finite exponent. Adding the identity preserves this unboundedness and gives the stated Hilbert invertibility.
