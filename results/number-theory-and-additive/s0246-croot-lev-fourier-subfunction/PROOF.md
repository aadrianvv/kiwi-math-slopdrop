# Fourier-close sets can have unmatched Fourier subfunctions

Let \(\widehat u(\xi)=p^{-1}\sum_{x\in\mathbb F_p}u(x)e^{-2\pi i\xi x/p}\), and write \({\mathbb E}_p\) for uniform expectation. For every sufficiently large prime \(p\), there are disjoint \(A_p,B_p\subset\mathbb F_p\) of equal size \((p-1)/2\), and \(H_p\subset A_p\) with \(|H_p|\ge |A_p|/4\), such that
\[
 \|\widehat{\mathbf1_{A_p}}-\widehat{\mathbf1_{B_p}}\|_\infty
 <e^{-\sqrt{\log p}},
 \qquad
 \inf_{0\le h_0\le\mathbf1_{B_p}}
       \max_{\xi\ne0} \big|\widehat{\mathbf1_{H_p}}(\xi)-\widehat h_0(\xi)\big|
 \ge c\,\frac{(\log p)^{-3/4}}{\log\log p}.
 \tag{1}
\]
Here \(c>0\) is absolute and \(h_0\) may be fractional, not only an indicator.

This gives a negative answer to [Croot–Lev, *Open Problems in Additive Combinatorics* (2007), §7.7, p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24). That question uses unnormalized Fourier coefficients, the same-density hypothesis \(\widehat f(0)=\widehat g(0)>p/(\log p)^A\), an input loss \(p e^{-\sqrt{\log p}}\), and asks for output loss \(p/(\log p)^B\) on nonzero frequencies for arbitrary fixed \(A,B>0\) and a fixed positive subfunction mass fraction \(\varepsilon\). In (1) one can take \(\varepsilon=1/4\), any fixed \(A>0\), and any \(B>3/4\), in particular \(B=1\). The last section records an elementary positive bound when \(B<1/2\); no exact transition value is claimed.

## 1. Forcing Fourier separation

For real \(\phi\) of mean zero, define \(\|\phi\|_{\mathrm A}=\sum_\xi|\widehat\phi(\xi)|\). For \(0\le f,g\le1\) set \(h=f\mathbf1_{\{\phi>0\}}\). Every \(h_0\) with \(0\le h_0\le g\) then satisfies
\[
 \|\phi\|_{\mathrm A}\max_{\xi\ne0}|\widehat h(\xi)-\widehat h_0(\xi)|
 \ \ge\ {\mathbb E}_p[(h-h_0)\phi]\ \ge\ {\mathbb E}_p[(f-g)\phi_+].
 \tag{2}
\]
The first inequality is Fourier inversion and uses \(\widehat\phi(0)=0\). The second holds pointwise before averaging, since \(\phi h_0\le\phi_+g\). We construct \(f-g\) with exponentially small individual Fourier coefficients but with a substantial correlation with \(\phi_+\).

## 2. Carry-free square waves on a prime cycle

On \(\mathbb T=\mathbb R/\mathbb Z\), let \(r(t)=1\) for \(0\le t<1/2\) and \(-1\) otherwise. Let \(\psi=F_D*r\), convolution with the Fejér kernel of order \(D\), using Fourier weights \(1-|j|/(D+1)\) for \(|j|\le D\). It is a real trigonometric polynomial of mean zero, with
\[
 |\psi|\le1,\qquad |\widehat\psi(j)|\le 2/(\pi |j|)\ (j\ne0),\qquad
 \sum_j|\widehat\psi(j)|\le C\log(D+1),\qquad \|\psi'\|_\infty\le CD.
\]
Indeed the square wave's nonzero coefficients have modulus \(2/(\pi |j|)\) for odd \(j\), and vanish for even \(j\). Furthermore
\[
 \int_{\mathbb T}|\psi-r|\le C\frac{\log(D+1)}{D+1},
 \tag{3}
\]
by \(\|r(\cdot-t)-r\|_1\le4\|t\|_{\mathbb T}\) and \(F_D(t)\le C\min(D+1,(D+1)^{-1}\|t\|_{\mathbb T}^{-2})\).

Take \(K=2\lceil 2\sqrt{\log p}\rceil\) even, \(D=K^{10}\), \(Q=4D\) even. Then \(Q^K=\exp(O(\sqrt{\log p}\log\log p))=p^{o(1)}\), in particular \(Q^K<p/2\) for large \(p\). For \(x\in\{0,\ldots,p-1\}\), define
\[
 \psi_j(x)=\psi(Q^j x/p),\quad r_j(x)=r(Q^j x/p)\quad (0\le j<K),\qquad
 \Delta=\prod_{j=0}^{K-1}\psi_j,\quad \phi=K^{-1}\sum_{j=0}^{K-1}\psi_j.
\]
The integer sums \(\sum_{j=0}^{K-1} a_j Q^j\) with \(|a_j|\le D\) are distinct modulo \(p\). Indeed, at the largest differing index \(j\), the leading difference has absolute value at least \(Q^j\), while the sum of preceding absolute differences is \(2D(Q^j-1)/(Q-1)<Q^j\). The whole absolute difference is less than \(Q^K<p\), so there is no modular alias. Every nonzero Fourier term of the product has all \(a_j\ne0\) because the one-coordinate mean is zero; thus no term lands at zero. It follows exactly that
\[
 \widehat\Delta(0)=\widehat\phi(0)=0,\qquad
 \|\widehat\Delta\|_\infty\le(2/\pi)^K\le e^{-(3/2)\sqrt{\log p}},\qquad
 \|\phi\|_{\mathrm A}\le C\log(D+1).
 \tag{4}
\]

In continuous uniform \(u\in[0,1)\), the signs \(r(Q^j u)\) are independent and fair: each is selected by whether the \((j+1)\)-st base-\(Q\) digit lies below \(Q/2\). The same sign vector on \(u=x/p\) is within \(Q^K/p\) in total variation of independent signs. Partition \([0,1)\) into the \(Q^K\) half-open cells of length \(Q^{-K}\); the \(p\)-grid counts on each cell differ from \(p/Q^K\) by at most one, and each cell determines the first \(K\) digits with the left-closed convention. Also, for each \(j\),
\[
 {\mathbb E}_p|\psi_j-r_j|
 \le C\frac{\log(D+1)}{D+1}+C D Q^j/p.
 \tag{5}
\]
For (5), the continuous periodic integrand \(u\mapsto|\psi(Q^ju)-r(Q^ju)|\), with its finitely many jumps allowed, has integral (3) and total variation at most \(CQ^j(D+1)\). The difference between its left grid sum and integral is at most this variation divided by \(p\) (sum the oscillations over grid cells). Thus the sum of errors in (5) is \(O(K\log D/D+Q^K/p)=o(K^{-3/2})\).

## 3. The reversible sign of the top Walsh coefficient and the witness mass

Let \(U=K^{-1}\sum_j r_j\) and \(V=\prod_j r_j\) on the grid. We have \(|\Delta-V|\le\sum_j|\psi_j-r_j|\), \(|\phi-U|\le K^{-1}\sum_j|\psi_j-r_j|\), and \(t\mapsto t_+\) is 1-Lipschitz. Consequently \({\mathbb E}_p[\Delta\phi_+]\) differs by \(o(K^{-3/2})\) from the independent-sign calculation
\[
 {\mathbb E}\left[\Big(\prod_{j=0}^{K-1}\varepsilon_j\Big)
                  \Big(K^{-1}\textstyle\sum_j\varepsilon_j\Big)_+\right]
 =(-1)^{m-1}\frac{2}{K\,2^K}\binom{K-2}{m-1},
 \qquad K=2m.
 \tag{6}
\]
Indeed before the factor \(1/(K2^K)\) the signed sum is \(\sum_{i=0}^{m-1}(-1)^i\binom K i(K-2i)\). Use \((K-2i)\binom K i=K[\binom{K-1}i-\binom{K-1}{i-1}]\) and the partial alternating-binomial formula. The result is \(K(-1)^{m-1}[\binom{K-2}{m-1}-\binom{K-2}{m-2}]=2(-1)^{m-1}\binom{K-2}{m-1}\). Stirling bounds show that (6) has magnitude \(\asymp K^{-3/2}\).

Put \(\sigma=(-1)^{m-1}\), \(f=(1+\sigma\Delta)/2\), \(g=(1-\sigma\Delta)/2\), and \(h=f\mathbf1_{\{\phi>0\}}\). These give fractional witnesses to (1) by (2), (4), and (6); both masses \({\mathbb E}_p f,{\mathbb E}_p g\) equal \(1/2\). For the subfunction mass, compare to \((1+\sigma V)\mathbf1_{\{U>0\}}/2\). The error from replacing \(f\) costs \(o(1)\) by (5). Except on \(U=0\), if the indicator changes then \(|\phi-U|\ge2/K\), so (5) and Markov give \(o(1)\) for this error too. The grid tie mass is \(O(K^{-1/2})\) by the digit total-variation bound and the central binomial bound. For independent signs the expectation of \((1+\sigma V)\mathbf1_{\{U>0\}}/2\) is \(1/4+O(K^{-1/2})\): the alternating term is \(2^{-K}(-1)^{m-1}\binom{K-1}{m-1}\) before the factor \(\sigma/2\), and the non-alternating term uses symmetry and the tie. It follows that \({\mathbb E}_p h=1/4+o(1)\), stronger than required.

To obtain the indicators in (1), choose independently Bernoulli \(X_x\) with mean \(f(x)\), starting from the complementary sets \(\{X_x=1\},\{X_x=0\}\). Bounded-variable concentration and a union bound over the real and imaginary parts of every Fourier mode, and over the two real tests \(\mathbf1_{\{\phi>0\}}\) and \(\phi_+\), give a realization in which all empirical mean errors are at most \(C\sqrt{\log p/p}\). This controls both the mass (use also frequency zero) and the \(\phi_+\) correlation of their difference \(2X-1\). Move \(O(\sqrt{p\log p})\) points from the larger set to the smaller one and discard a single point so that both have size \((p-1)/2\). All the stated error bounds change by at most another \(O(\sqrt{\log p/p})\), because every test has modulus at most one. Denote the resulting sets by \(A_p,B_p\), and set \(H_p=A_p\cap\{\phi>0\}\). This error is negligible relative both to the slack \(e^{-\sqrt{\log p}}-e^{-(3/2)\sqrt{\log p}}\) and to \(K^{-3/2}\). Apply (2) again with the rounded indicators to finish the proof.

## 4. A complementary modulus

In general, if \(0\le f,g\le1\) have equal mass and \(\|\widehat f-\widehat g\|_\infty\le\delta\) for \(0<\delta<1/2\), every \(0\le h\le f\) has \(0\le h_0\le g\) with
\[
 \max_{\xi\ne0}|\widehat h(\xi)-\widehat h_0(\xi)|\le C/\log(1/\delta).
 \tag{7}
\]
In fact, distance from \(\widehat h|_{\xi\ne0}\) to the compact convex set of allowable \(\widehat h_0|_{\xi\ne0}\), in the supremum norm, equals the supremum of the separation gaps over real linear functionals of norm at most one. On the conjugate-symmetric Fourier coordinates these are exactly \({\mathbb E}_p[(h-h_0)\phi]\) with real mean-zero \(\phi\), \(\|\phi\|_{\mathrm A}\le1\), by extending the functional through Hahn–Banach and conjugate symmetrizing its coefficient vector. For a given \(\phi\) the optimal allowable \(h_0\) for this gap is \(g\mathbf1_{\{\phi>0\}}\), so that the gap is bounded by \({\mathbb E}_p[(f-g)\phi_+]\).

For \(|t|\le1\), the degree-\(k\) truncation \(P_k(t)\) of the Chebyshev series of \(t_+=(t+|t|)/2\) has uniform error \(C/k\) (the Fourier coefficients of \(|\cos\theta|\) are \(O((1+|j|)^{-2})\)). Since the Fourier algebra norm is submultiplicative and \(\|\phi\|_{\mathrm A}\le1\), the recurrence \(T_{j+1}=2tT_j-T_{j-1}\) gives \(\|T_j(\phi)\|_{\mathrm A}\le(1+\sqrt2)^j\). Therefore \(\|P_k(\phi)\|_{\mathrm A}\le C(1+\sqrt2)^k\) and the dual gap is at most \(C/k+C\delta(1+\sqrt2)^k\). Taking \(k\) a sufficiently small positive constant times \(\log(1/\delta)\) proves (7). This is the usual separating-hyperplane and polynomial-approximation mechanism in the dense-model literature, as in [Reingold–Trevisan–Tulsiani–Vadhan, arXiv:0806.0381](https://arxiv.org/abs/0806.0381); the negative construction above concerns the specified Fourier tests and the Croot–Lev quantitative subfunction question, not a contradiction to those general dense-model theorems.
