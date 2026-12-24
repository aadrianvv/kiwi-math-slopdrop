# The sharp small-density constant for adding the primes

Write \(\underline d\) for lower asymptotic density on the positive integers, \(\mathcal P\) for the set of positive primes, and \(\gamma\) for Euler's constant. Then
\[
 \boxed{\displaystyle
 \lim_{\alpha\downarrow0}\log\log(1/\alpha)\,
 \inf_{\underline d(A)\ge\alpha}\underline d(A+\mathcal P)
 =e^{-\gamma}.}
 \tag{1}
\]
The same limit holds with the infimum restricted to sets of natural density exactly \(\alpha\).

[Ruzsa, Acta Arith. 49 (1988), Theorem 3, p. 283](https://matwbn.icm.edu.pl/ksiazki/aa/aa49/aa4936.pdf#page=2) proved this order with unspecified absolute constants and gave the matching-order primorial construction. [Renling Jin's CANT 2009 question 2009.4.2, p. 8](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/CANTProblemSessions.pdf#page=8) asks for the right function of \(\underline d(A)\); (1) determines its sharp small-density asymptotic, not its value at each fixed density. [Ramaré–Ruzsa 2001, Corollary 2 and Theorem 3](https://www.numdam.org/article/JTNB_2001__13_2_559_0.pdf#page=5) prove order bounds in more general sifted settings and use closely related CRT moment estimates. [Matomäki 2013, Theorems 1.1 and 1.3](https://www.impan.pl/shop/en/publication/transaction/download/product/82347#page=2) obtains the sharp constant in the different model in which **both** summands are subsets of the primes (both measured by their relative densities there). The single-prime-summand result of [Zhao 2025](https://arxiv.org/abs/2503.03402) for finite sets is an order bound with an unspecified constant. A focused search did not locate (1). The new direction is the sharp uniform lower bound; for the upper bound we use Ruzsa's construction with Mertens' product theorem.

## 1. Approximate prime weights by a periodic model in Fourier norm

Let \(W=\prod_{p\le w}p\) for fixed \(w\ge3\), and set \(K_W(n)=(W/\varphi(W))1_{\{(n,W)=1\}}\). Put \(e(t)=e^{2\pi i t}\), and \(\Lambda_{\mathcal P}(n)=1_{\{n\in\mathcal P\}}\log n\) for positive \(n\), extended by zero elsewhere. Then
\[
 \limsup_{N\to\infty}\frac1N\sup_{\theta\in\mathbb R}
 \left|\sum_{n=1}^N(\Lambda_{\mathcal P}(n)-K_W(n))e(n\theta)\right|
 \ \le\ \frac1{w-1}.
 \tag{2}
\]
Here \(N\to\infty\) is taken first, keeping all of \(W\) fixed.

To check (2), replacing \(\Lambda_{\mathcal P}\) by the von Mangoldt function changes the sum by \(O(\sqrt N(\log N)^2)=o(N)\). Take \(Q=(\log N)^{20}\) and a Dirichlet approximation \(\theta=a/q+\beta\) modulo 1 with \((a,q)=1,\ q\le \lfloor N/Q\rfloor,\ |\beta|\le1/(q\lfloor N/Q\rfloor)\). In particular \(|\beta|\le q^{-2}\). If \(q>Q\), the classical [Vinogradov–Vaughan bound](https://doi.org/10.1112/S0025579300009025)
\[
 \left|\sum_{n\le N}\Lambda(n)e(n\theta)\right|
 \ll (Nq^{-1/2}+N^{4/5}+(Nq)^{1/2})(\log(2N))^4
\]
gives \(o(N)\), uniformly in these approximations. If \(q\le Q\), the Siegel–Walfisz theorem, followed by partial summation, gives uniformly
\[
 \sum_{n\le N}\Lambda(n)e(n\theta)
 =\frac{\mu(q)}{\varphi(q)}\sum_{n\le N}e(n\beta)+o(N).
 \tag{3}
\]
Indeed, before partial summation the sums with phase \(a/q\) up to any \(t\le N\) have main term \(\mu(q)t/\varphi(q)\) and error \(O_C(N/(\log N)^C)\) for arbitrary fixed \(C\), by summing the progression estimates, with the non-coprime prime powers negligible. For very small \(t\le N/(\log N)^{C+2}\) one can instead use \(\sum_{n\le t}\Lambda(n)\le t\log N\); for other \(t\) the modulus is at most a fixed power of \(\log t\). Partial summation costs \(1+N|\beta|=O(Q)\), and the integral main term can be replaced by the displayed geometric sum with \(o(N)\) error.

The finite Fourier expansion of \(K_W\) has coefficient \(\mu(q')/\varphi(q')\) at each reduced frequency of denominator \(q'\mid W\), by the Ramanujan sum over the units. For a given \(\theta=a/q+\beta\), every one of these rational frequencies different from \(a/q\) is at circle distance at least \(1/(2qW)\) from \(\theta\) for large \(N\), because distinct fractions are at distance at least \(1/(qW)\) and \(|\beta|\ll Q/(qN)\). Its geometric sum is \(O(qW)\). The sum of these errors is \(O_W(q)=o(N)\) even on the minor arcs. A matching term exists exactly when \(q\mid W\), in which case \(q\le Q\) for large \(N\) and its main term is the one in (3). Otherwise either \(\mu(q)=0\) or \(q\) has a prime factor \(>w\) and \(|\mu(q)|/\varphi(q)\le1/(w-1)\). This proves (2).

## 2. A sharp second moment for every residue distribution

Use normalized Haar averages and convolution on \(\mathbb Z/W\mathbb Z\). Suppose \(0\le f\le1\) has mean \(s\ge\alpha/2\). Put \(M=\log(2/\alpha)\), \(k=\lceil M\log M\rceil\), and \(z=4k+4\), for \(\alpha\) sufficiently small. We claim, uniformly in \(w\ge z\),
\[
  \|f*K_W\|_2^2\le s^2D(\alpha),\qquad
  D(\alpha)=\prod_{p\le z}\frac p{p-1}\,\exp(M/k+C/z)
        =(e^\gamma+o(1))\log\log(1/\alpha).
 \tag{4}
\]

To prove it, let \(X,X'\) be independently sampled with Haar density \(f/s\). Then \(\|f*K_W\|_2^2/s^2=\mathbb E[C_W(X-X')]\), where \(C_W(d)=\mathbb E_r K_W(r)K_W(r+d)\). By CRT, \(C_W(d)\) is the product over \(p\le w\) of \(p/(p-1)\) if \(p\mid d\), and \(p(p-2)/(p-1)^2\le1\) otherwise. Hence
\[
 C_W(d)\le \prod_{p\le z}\frac p{p-1}\ B(d),\qquad
 B(d)=\prod_{z<p\le w}\left(1+\frac{1_{\{p\mid d\}}}{p-1}\right).
\]
The difference law has Haar density \(h\) with \(\int h=1\) and \(h\le1/s\le2/\alpha\). Hölder gives \(\int hB\le \exp(M/k)\|B\|_k\). Under Haar, the events \(p\mid d\) are independent with probabilities \(1/p\). As \(k/(p-1)\le1/2\) for \(p>z\),
\[
 \mathbb E_{\mathrm{Haar}} B^k
 =\prod_{z<p\le w}\left(1+\frac{(1+1/(p-1))^k-1}{p}\right)
 \le\exp\left(Ck\sum_{p>z}\frac1{p^2}\right)
 \le e^{Ck/z}.
\]
This proves the moment bound. Mertens' product theorem, \(M/k=o(1)\), and \(\log z\sim\log\log(1/\alpha)\) give the last assertion in (4). No prime-pair asymptotic is needed.

## 3. Transfer without a fixed loss from the ends of the interval

Fix \(\alpha,\eta>0\) with \(0<\eta<1\), and keep \(w\ge z\) fixed for now. Set \(L=W\lfloor\eta N/W\rfloor\), \(A_N=A\cap[1,L]\), and \(s_N=|A_N|/L\), so \(s_N\ge\alpha/2\) for large \(N\). On \(I_N=\{L+1,\ldots,N\}\) put
\[
 F_N(n)=L^{-1}\sum_{a\in A_N}\Lambda_{\mathcal P}(n-a),\qquad
 F_N^W(n)=L^{-1}\sum_{a\in A_N}K_W(n-a).
\]
Here \(F_N^W(n)=(f_N*K_W)(n\bmod W)\), with \(f_N(r)=W|A_N\cap(r+W\mathbb Z)|/L\in[0,1]\) of mean \(s_N\). Thus the mean against counting measure \(1/N\) on \(I_N\) is \((1-\eta+o(1))s_N\), and the corresponding \(L^2\) norm is at most \((\sqrt{(1-\eta)D(\alpha)}+o(1))s_N\), by (4) and the equidistribution of residue classes in the interval. These errors are uniform in the varying \(f_N\) for fixed \(W\), since \(F_N^W\le (W/\varphi(W))s_N\).

For the difference, truncate both weights to \([1,N]\) before convolving on \(\mathbb Z\); truncation does not change the displayed expressions on \(I_N\). Parseval on the circle and (2) give
\[
 \frac{\|(F_N-F_N^W)1_{I_N}\|_{\ell^2(\mathbb Z)}}{\sqrt N}
 \le \sqrt{\frac{s_NN}{L}}\left(\frac1{w-1}+o_w(1)\right)
 \le s_N\left(\frac{C_{\alpha,\eta}}{w-1}+o_w(1)\right).
\]
The normalized mean difference is bounded by the same quantity. Since \(F_N\ge0\) and can be nonzero only at a member of \(A+\mathcal P\), Cauchy–Schwarz gives
\[
 \frac{|(A+\mathcal P)\cap[1,N]|}{N}\ \ge\
 \frac{\left(N^{-1}\sum_{n\in I_N}F_N(n)\right)^2}
 {N^{-1}\sum_{n\in I_N}F_N(n)^2}
\]
when the denominator is nonzero; for large \(w\) the lower mean estimate ensures this. Take the lower limit in \(N\), then \(w\to\infty\) (the bound \(D(\alpha)\) was uniform), and finally \(\eta\downarrow0\). The result is \(\underline d(A+\mathcal P)\ge1/D(\alpha)\), giving the sharp lower side of (1).

For the upper side let \(W\) now be the largest primorial at most \(1/\alpha\). By the prime number theorem, its largest prime \(w\) satisfies \(w\sim\log(1/\alpha)\). Take \(A\) to be the multiples of \(W\), or a subset of those multiples of natural density exactly \(\alpha\) (select the required proportion \(\alpha W\) of their indices). The attainable residue classes of \(A+\mathcal P\) modulo \(W\) lie among the units and the at most \(\pi(w)\) exceptional prime residues from prime divisors of \(W\). Therefore its lower density is at most
\[
 \frac{\varphi(W)+\pi(w)}W
   =\frac{e^{-\gamma}+o(1)}{\log\log(1/\alpha)}
\]
by Mertens' product theorem. This completes (1).