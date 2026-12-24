# Exact interior poles of the interval logarithmic heat kernel

Research proof, 18 December 2026. Companion to the circle and interval-endpoint residue theorem. There is a missing term in the printed odd interior residues, so the actual spectral residues and the conjectured finite sums are treated separately. For the sums we use the explicit Taylor coefficient convention of the source's Lemma 2.11, eq. (2.45); see §4 for a separate typographical discrepancy in (1.14).

## 1. Result and priority

Let \(0<\alpha<\pi\), \(x=\cos\alpha\), \(H_n=\sum_{h=1}^n h^{-1}\) with \(H_0=0\), and \(q_n=n+1/2\). Use [Rosenzweig–Stanfill's normalization, arXiv:2606.04225v1, eqs. (1.9)–(1.11)](https://arxiv.org/pdf/2606.04225v1#page=3). Thus the heat diagonal is \(K(t)=\sum_{n\ge0}q_nP_n(x)^2e^{-tH_n}\). Also put \(U(t)=\sum_{n\ge0}P_n(x)^2e^{-tH_n}\).

**Theorem.** The poles of \(K\) are simple, exactly \(1,-1,-3,-5,\ldots\); at \(t=1-2k\), \(k\ge0\), the sign of its residue is \((-1)^k\). The poles of \(U\) are simple, exactly \(0,-2,-4,\ldots\); at \(t=-2k\) the sign is again \((-1)^k\). These statements hold at **every** interior angle. In the two summands of equation (1.13) with the coefficient convention (2.45), the second summand vanishes at odd \(m\) and is nonzero at every even \(m\); the first summand is nonzero at every \(m\ge0\); the two sum to zero at even \(m\). At odd \(m\), the actual heat residue is (1.13) **plus**
\[
 \frac{e^{m\gamma}}{\pi\sin\alpha}\,p_{m+1,S_2}(-m).
 \tag{1}
\]
This correction is absent at even \(m\). For example, at \(t=-1\) and \(\alpha=\pi/2\), the actual residue is \(-e^\gamma/(12\pi)\), whereas (1.13) gives \(-e^\gamma/(8\pi)\).

For a sharp equivalent fix \(\alpha\), let \(\rho=2\min(\alpha,\pi-\alpha)\), and let \(\delta=2\) if \(\alpha=\pi/2\), otherwise \(\delta=1\). As \(k\to\infty\),
\[
 \operatorname{Res}_{t=1-2k}K(t)
 \sim(-1)^k\frac{\delta\,e^{(2k-1)\gamma}}{\pi^2\sin\alpha}
           \frac{(2k)!}{k\rho^{2k}},
 \qquad
 \operatorname{Res}_{t=-2k}U(t)
 \sim(-1)^k\frac{\delta\,e^{2k\gamma}}{\pi^2\sin\alpha}
           \frac{(2k)!}{k\rho^{2k}}.
 \tag{2}
\]

With the unambiguous coefficient convention (2.45), this proves the two remaining nonvanishing claims of [Open Problem 1.6(ii)–(iii), p. 4](https://arxiv.org/pdf/2606.04225v1#page=4), as well as giving exact real signs and correcting the odd residue formula in their Theorem 1.5. The paper already proved the meromorphic continuation and candidate pole locations. The [TrureTuring formal theorem for 1.6(iv)](https://www.trureturing.org/research/rosenzweig-stanfill-2026-open-problem-1-6-even-residues/) already proves the even-index cancellation with that convention; it explicitly does not address 1.6(i)–(iii) or the analytic classification. Searches for the precise question numbers, arXiv identifier, and interior Legendre residue nonvanishing did not find an earlier proof of (ii)–(iii) or the correction (1). See the companion for 1.6(i), the known 1.3 circle nonvanishing, and the simultaneous endpoint and circle signs.

## 2. Centered Legendre generating function

Write \(F(z)={}_2F_1(1/2,1/2;1;z)\), and \(b=\sin\alpha>0\). The [Legendre product formula, DLMF 18.17.6](https://dlmf.nist.gov/18.17.E6) and its [generating function, DLMF 18.12.11](https://dlmf.nist.gov/18.12.E11) give, for \(s>0\),
\[
\begin{split}
 G(s)&=\sum_{n\ge0}P_n(x)^2 e^{-q_ns}\\
 &=\frac1\pi\int_0^{\pi/2}
        \frac{d\theta}{\sqrt{\sinh^2(s/2)+b^2\sin^2\theta}}
 =\frac{1}{2b}(1+\varepsilon^2)^{-1/2}
     F((1+\varepsilon^2)^{-1}),\qquad \varepsilon=\frac{\sinh(s/2)}{b}.
\end{split}
 \tag{3}
\]
Indeed the Legendre argument in the product is \(1-2b^2\sin^2(\varphi/2)\), and \((1-z)^2+4zb^2\sin^2(\varphi/2)=4z(\sinh^2(s/2)+b^2\sin^2(\varphi/2))\) for \(z=e^{-s}\). The last equality is the hypergeometric beta integral after reflecting \(\theta\).

By [DLMF 15.8.10](https://dlmf.nist.gov/15.8.E10), \(F(z)=-\pi^{-1}F(1-z)\log(1-z)+\) a function analytic at \(z=1\). Here \(\log(1-z)=2\log s+\) an even analytic term near \(s=0^+\). The [Pfaff transformation, DLMF 15.8.1](https://dlmf.nist.gov/15.8.E1) gives \((1+\varepsilon^2)^{-1/2}F(\varepsilon^2/(1+\varepsilon^2))=F(-\varepsilon^2)\). Consequently
\[
 G(s)=-\frac{\log s}{\pi b}\,
      F\!\left(-\frac{\sinh^2(s/2)}{b^2}\right)+\text{even analytic at }s=0 .
 \tag{4}
\]

For \(\mathcal J(w)=\sum_{n\ge0}q_n^{-w}P_n(x)^2\), Mellin transform (3) initially for \(\Re w>1\), then subtract Taylor and logarithmic terms at zero to arbitrary order. In (4) a logarithmic term \(a s^{2k}\log s\) contributes \(-a/[\Gamma(w)(w+2k)^2]\); the reciprocal gamma has a simple zero with derivative \((2k)!\) there. The analytic Taylor terms give simple Mellin poles, all killed by the reciprocal gamma. The integral on \([1,\infty)\) is entire before multiplying by the reciprocal gamma since \(G(s)=O(e^{-s/2})\). Hence the only possible poles of \(\mathcal J\) are simple at \(w=-2k\), with residues
\[
 \frac{(-1)^k}{\pi b}d_k(\alpha),\quad
 d_k(\alpha)=(2k)![y^{2k}]F\!\left(\frac{\sin^2(y/2)}{b^2}\right),\quad d_0=1.
 \tag{5}
\]

As in the companion, put
\[
 D(u)=\sum_{j\ge1}D_j u^j,\quad
 D_j=\frac{4(2j-1)!\eta(2j)}{(2\pi)^{2j}},\quad
 A(u)=\sum_{j\ge1}(-1)^{j+1}D_j u^j,\quad A(-u)=-D(u).
\]
Centered digamma gives \(H_n=\log q_n+\gamma+\tfrac12\sum_{j=1}^N (-1)^{j+1}D_j q_n^{-2j}+O_N(q_n^{-2N-2})\). Let \(C_\alpha(u)=\sum_{j\ge0}d_j(\alpha)u^j\), a formal series. Expand \(e^{-tH_n}\) to order \(q_n^{-2N}\) and use (5); for \(U\) the finite terms are \(e^{-\gamma t}[u^j]e^{-tA(u)/2}\,\mathcal J(t+2j)\), and for \(K\) use \(\mathcal J(t+2j-1)\) instead. The remainders are locally uniformly convergent respectively on \(\Re t>-2N-1\) and \(\Re t>-2N\), since \(|P_n(x)|\le1\) on the interval. It follows that
\[
\begin{split}
 \operatorname{Res}_{t=-2k}U(t)
   &=\frac{(-1)^k e^{2k\gamma}}{\pi b}[u^k]C_\alpha(u)e^{-kD(u)},\\
 \operatorname{Res}_{t=1-2k}K(t)
   &=\frac{(-1)^k e^{(2k-1)\gamma}}{\pi b}
          [u^k]C_\alpha(u)e^{-(k-1/2)D(u)}.
\end{split}
 \tag{6}
\]
For \(k=0\) the coefficients are 1 even in the second line. There are no other possible poles.

## 3. Uniform strict positivity at the relevant indices

First we prove the ratio inequality
\[
 \frac{d_k(\alpha)}{(2k)!}\ \ge\
 \frac{1}{2\pi^2}\frac{d_{k-1}(\alpha)}{(2k-2)!}\quad(k\ge1).
 \tag{7}
\]
At the equator, \(f(y)=F(\sin^2(y/2))\) satisfies \(f''+\cot(y)f'-f/4=0\) by the hypergeometric differential equation. Put \(c_j=\pi^{2j}[y^{2j}]f(y)\). The classical expansion \(1/y-\cot y=2\sum_{l\ge1}\zeta(2l)y^{2l-1}/\pi^{2l}\) follows from the sine product. Equating coefficients in \(f''+f'/y=f/4+(1/y-\cot y)f'\) gives
\[
 k^2c_k=L c_{k-1}+\sum_{j=1}^{k-1}j\,\zeta(2(k-j))c_j,\quad
 c_0=1,\quad L=\pi^2/16.
\]
All coefficients are positive. We have \(c_1=L\ge1/2\). Since \(\zeta(s+2)\ge(3/5)\zeta(s)\) for \(s\ge2\), the induction hypothesis \(c_{k-2}\le2c_{k-1}\) gives
\[
 \frac{k^2 c_k}{c_{k-1}}
 \ge L+(k-1)\zeta(2)+\tfrac35((k-1)^2-2L)
 \ge \tfrac35(k-1)^2+\tfrac85(k-1)-\tfrac18 > \tfrac12k^2
 \quad(k\ge2).
\]
Here \(\zeta(2)\ge8/5,\ L\le5/8\), and the final difference is \(k^2/10+2k/5-9/8>0\). This gives (7) at the equator. For any \(\alpha\), set \(T(y)=2\arcsin(\sin(y/2)/b)\), as a series near zero. Its derivative is
\[
 T'(y)=b^{-1}\{1-(b^{-2}-1)\tan^2(y/2)\}^{-1/2},
\]
which has nonnegative coefficients; \(T\) is odd with linear coefficient \(b^{-1}\ge1\). Thus \(\Phi(z)=T(\sqrt z)^2\) has no constant, has nonnegative coefficients, and \(\Phi(z)\) dominates \(z\) coefficientwise. Write \(g(z)=f(\sqrt z)\). The equatorial statement is that \((1-z/(2\pi^2))g(z)\) has nonnegative coefficients. Compose with \(\Phi\) and add \((\Phi(z)-z)g(\Phi(z))/(2\pi^2)\); this proves (7) at \(\alpha\) since \(g(\Phi(z))=F(\sin^2(\sqrt z/2)/b^2)\).

We claim, uniformly for \(0\le v\le k\) and all \(\alpha\),
\[
 [u^k]C_\alpha(u)e^{-vD(u)}>0,\qquad
 \frac{[u^k]C_\alpha(u)e^{-vD(u)}}{d_k(\alpha)}\longrightarrow1
 \quad(k\to\infty).
 \tag{8}
\]
For \(k=1\) the coefficient is \(d_1-vD_1\); here \(d_1=1/(8b^2)\), \(D_1=1/12\), so positivity is strict. For \(k\ge2\), all negative exponential terms have odd degree \(r\ge1\) in \(D\). For \(r\le j\le k\) the total from exponential degree \(r\) and \(u\)-degree \(j\) in that term, in absolute value relative to \(d_k(\alpha)\), is bounded by
\[
 T_{k,r,j}=\frac{(4k)^r 2^{-j}}{r!}\frac{(2k-2j)!}{(2k)!}
            \sum_{\substack{j_1+\cdots+j_r=j\\j_i\ge1}}
                        \prod_i(2j_i-1)! .
 \tag{9}
\]
This uses (7) iteratively and \(D_j\le4(2j-1)!/(2\pi)^{2j}\). For fixed \(r,j\), \(T_{k,r,j}\) decreases in \(k\ge j\), since the logarithmic derivative of \(k^r/\prod_{h=0}^{2j-1}(2k-h)\) is at most \((r-2j)/k<0\).

For \(r=1\), \(T_{k,1,j}=4k\,2^{-j}/(2j\binom{2k}{2j})\). At \(k=2\) the total is \(1/3+1/2=5/6\) and there are no other odd \(r\). For \(k\ge3\) the endpoint \(j=k\) costs at most \(1/4\), \(j=1\) costs at most \(1/5\), and \(2\le j<k\) costs in total at most \(1/10\), by bounding the individual terms by \(T_{j+1,1,j}=2^{1-j}/(j(2j+1))\).

For higher \(r\), at \(k=j\) use the maximum composition factorial product \((2j-2r+1)!\), obtained by moving units to the largest part. As in the companion, cancellation of \(r-1\) even factors against \(\binom{j-1}{r-1}\) gives
\[
 T_{j,r,j}\le 2^{1-j}\,
 \frac{(2j)^{r-1}}{r!(r-1)!\prod_{\ell=1}^{r-1}(2j-2\ell+1)}
 \le 2^{1-j}B_r,\quad B_r=\frac{2^r(2r)^{r-1}}{(2r)!(r-1)!}.
\]
The last displayed product is maximized at \(j=r\). Here \(B_3=1/5\), and \(B_{r+1}/B_r=2(1+1/r)^{r-1}/(r(2r+1))<1/3\) for \(r\ge3\). It follows that \(\sum_{j\ge3}\sum_{r=3}^j T_{j,r,j}\le (1/2)(3/10)=3/20\). For \(k\ge3\) the sum of all negative terms is at most \(1/4+1/5+1/10+3/20=7/10<1\). Finally, the same bounds, including finite \(B_2\), give a summable majorant for the absolute sum over every \(r,j\). Each fixed \(T_{k,r,j}\) tends to zero. Dominated convergence gives the uniform equivalent in (8). Apply this to (6), with \(v=k\) or \(v=k-1/2\).

For completeness, the explicit fixed-angle equivalent in (2) follows from
\[
 d_k(\alpha)\sim \frac{\delta}{\pi k}(2k)!\rho^{-2k}.
 \tag{10}
\]
To see this, in \(F(Z)\) set \(Z=\sin^2(\sqrt z/2)/b^2\) (an entire function of \(z\)). The only \(z\) on or inside \(|z|=\rho^2\) where \(Z\) reaches the cut \([1,\infty)\) is \(z=\rho^2\). Indeed, for \(y=\sqrt z\) with \(|y|\le\rho\le\pi\), any real \(\cos y\) requires \(y\) real or \(\Re y=0,\pm\pi\); a purely imaginary \(y\) has \(\cos y\ge1\), and the possibilities \(\Re y=\pm\pi\) reduce to the real endpoints when \(|y|\le\pi\). At \(z=\rho^2\), \(1-Z\) vanishes to order \(\delta\). The local logarithmic expansion therefore gives \(-(\delta/\pi)\log(1-z/\rho^2)\) plus a function analytic there and an error \(O((1-z/\rho^2)\log(1-z/\rho^2))\). The analytic-log representation extends near that point into a slit neighborhood (including the equator's double zero by factoring out \((1-z/\rho^2)^2\)); at other circle points it is already analytic. The [Flajolet–Odlyzko logarithmic transfer theorem](https://epubs.siam.org/doi/10.1137/0403019) gives (10) on the resulting indented disk. Equation (8) now yields (2). The explicit equivalent (10) is only claimed for fixed \(\alpha\).

## 4. Source coefficients and the missing term

There is a separate typographical discrepancy in the source: [its introductory equation (1.14)](https://arxiv.org/html/2606.04225v1#Thmtheorem1.5) has a stray \((\alpha)\) immediately after \(\operatorname{Li}_{-j}(e^{2i\alpha})\), absent from [the Taylor definition (2.45)](https://arxiv.org/html/2606.04225v1#Thmlemma2.11) and from the derived eq. (2.52). Those later formulas determine the intended coefficients. Reading the stray token as multiplication by \(\alpha\) would give \(c_1=\alpha/(4b)\) instead of \(1/(4b)\) when \(\alpha\ne\pi/2\); then even the \(m=0\) bracket in (1.13) becomes \((1-\alpha)/(4b)\), and the \(m=1\) second summand including its prefactor becomes \(e^\gamma(1-\alpha)/(4\pi b)\). Such a reading defeats the proposed parities. The remainder of this section uses (2.45). The missing \(\ell=0\) residue term below is independent of this stray token.

Use the n-centered (rather than \(q_n\)-centered) unweighted series \(J_0(w)=\sum_{n\ge1}n^{-w}P_n(x)^2\). The coefficient of \(-2\log s/\pi\) in \(\sum_{n\ge1}P_n(x)^2e^{-ns}=e^{s/2}G(s)-1\) is
\[
 B_\alpha(s)=\frac{e^{s/2}}{2b}F\!\left(-\frac{\sinh^2(s/2)}{b^2}\right).
\]
This is exactly \(Q_\alpha(s)F(1-H_{\alpha,\alpha}(s))\) in [the primary equations (2.42), (2.45), (2.54)–(2.56)](https://arxiv.org/pdf/2606.04225v1#page=13) by Pfaff as above. Thus its coefficient of \(s^\ell\) is the inner finite sum in (1.13), including at \(\alpha=\pi/2\). Mellin transform gives
\[
 \operatorname{Res}_{w=-\ell}J_0(w)=(2/\pi)(-1)^\ell\ell![s^\ell]B_\alpha(s),
 \qquad \ell\ge0,
\]
where a zero value denotes regularity. This includes \(\ell=0\), as in the source's own (2.58).

Now expand \(e^{-tH_n}\) in \(n^{-1}\) using \(p_{j,S_2}(t)\), as in the primary (2.1), (2.8) and (2.29)–(2.30). The part with spectral weight \(1/2\) gives exactly the second line of (1.13), including the common prefactor, because \(w=t+j=-\ell\) implies \(j=m-\ell\) at \(t=-m\); hence \(0\le\ell\le m\). It is half the residue of \(U\). The part with weight \(n\) has \(w=t+j-1=-\ell\), so \(j=m+1-\ell\) and \(0\le\ell\le m+1\), **not** \(1\le\ell\le m+1\). This proves the correction (1), and shows why it is missing in the first line of (1.13) and in (2.59).

For integer \(m\ge0\), \(p_{m+1,S_2}(-m)\) is the Laurent coefficient of \(n^{-1}\) in the formal asymptotic expansion of \(\exp(m\psi(n+1))\). That coefficient is invariant under replacing \(n\) by \(q_n=n+1/2\): terms of nonnegative integer degree contribute only polynomials, the inverse first power preserves its coefficient, and lower powers cannot contribute. The \(q_n\) expansion is \(q_n^m\exp((m/2)A(q_n^{-2}))\). It therefore gives zero when \(m\) is even. When \(m=2k-1\), \(k\ge1\), the coefficient is \([u^k]\exp((k-1/2)A(u))\), whose sign is \((-1)^{k+1}\) by the companion (equivalently, the factorial domination for that pure digamma coefficient). This is opposite to the actual heat residue's sign \((-1)^k\), so subtracting the omitted term cannot cancel the printed first line at any odd \(m\). At even \(m\) the actual total is zero and the omitted term is zero; the first printed line is negative the nonzero second line. This proves every asserted parity and nonvanishing with the intended coefficients, including \(m=0\). For the example at \(t=-1\), use \(d_1=1/(8b^2)\), \(D_1=1/12\) in (6), and \(p_{2,S_2}(-1)=1/24\) in (1).