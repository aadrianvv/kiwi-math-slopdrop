# Three monotonicity laws for lattice Rényi parking and the microscopic gap profile

Research proof, 19 December 2026.

Park disjoint blocks of \(a\) consecutive sites on a long one-dimensional lattice interval by repeatedly choosing uniformly among currently admissible block positions, until jamming. Let \(m_a\) be the limiting occupied proportion, and \(g_{a;h}\) the limiting expected number per site of gaps of \(h\) empty sites, \(0\le h\le a-1\). End gaps do not affect these limits.

**Theorem.** 
1. The occupied proportions \(m_a\) strictly decrease for all integers \(a\ge1\). This proves the conjecture from [Pinsky's 2014 book, ch. 3](https://link.springer.com/book/10.1007/978-3-319-07965-3), explicitly identified as still open in [Pinsky, 5 August 2026, §1 after Theorem 1](https://arxiv.org/pdf/2608.04730#page=2).
2. For every integer \(a\ge2\), \(h\,g_{a;h}\) is strictly increasing on \(0\le h\le a-1\). This proves the separate gap-weight question raised after Eq. (1.4) in [Pinsky 2026, p. 5](https://arxiv.org/pdf/2608.04730#page=5).
3. In the exact notation of [Clay–Simányi, arXiv v1 June 2014, published 2016, §4](https://arxiv.org/pdf/1406.1781#page=7), put \(k=a-1\), \(r=k+h\), and \(D(k,k+h)=(a+h)g_{a;h}\). This is the length-weighted density including the block, not the raw count. For each \(k\), \(D(k,r)\) strictly decreases in \(r\); its exact integral extension is a completely monotone Hausdorff moment sequence. Its local scaling limit and CDF have the normalization in their (4.1)–(4.2), and we give a two-term microscopic profile including the smallest gaps. The remaining longest-gap monotone convergence in their §4 is already a short consequence of Pinsky's explicit endpoint formula and is credited accordingly.

**Priority.** The proof takes the exact one-dimensional coverage formula and the exact raw-gap integrals as prior, substantially predating the present argument: see [Klaassen–Runnenburg, 2001 preprint/2003 publication, Lemma 3.1 and §4](https://arxiv.org/pdf/math/0112056#page=7), and [Pinsky 2026, Theorems 1–3](https://arxiv.org/pdf/2608.04730#page=4), which in particular includes the raw-gap integral for \(h=0\), its exact longest-gap value, and the weak continuum limit of the raw-gap empirical distribution. The continuum parking constant and continuum gap law also have older primary sources ([Bánkövi 1962, cited at Pinsky pp. 6–7](https://arxiv.org/pdf/2608.04730#page=6); Mannion 1976 is cited at Clay–Simányi §4). We do not present any of those results as new. The main new points are the three finite monotonicity laws and quantitative local and microscopic lattice gap asymptotics. A targeted search did not locate those proofs in the primary literature.

## 1. The coverage monotonicity

For \(k\ge0\), let
\[
 E_k(u)=\exp\left[-2\sum_{j=1}^k\frac{1-u^j}{j}\right],
 \qquad 0\le u\le1,
\]
with empty sum zero. The prior formulas are
\[
 m_a=a\int_0^1 E_{a-1}(u)\,du,\qquad
 g_{a;h}=2\int_0^1 u^h(1-u) E_{a-1}(u)\,du.                              \tag{1}
\]
To compare \(m_{a+1}\) and \(m_a\), take \(U\) with density proportional to \(E_{a-1}(u)\) and put \(X=1-U^a\). Integrating the derivatives of \(u(1-u)E_{a-1}(u)\) and \(u^{a+1}(1-u)E_{a-1}(u)\), which vanish at the endpoints, gives
\[
 \mathbb E U^a=\frac12,\qquad
 2\mathbb E U^{2a}=\frac{a+1}{2}-a\,\mathbb E U^{a+1}.
\]
Here the two derivatives are \(E_{a-1}(1-2u^a)\) and \(u^a E_{a-1}[(a+1)-a u-2u^a]\), respectively. Thus \(\mathbb EX=1/2\), \(\mathbb EX^2=\mathbb EU^{2a}\), and Jensen's inequality for \((U^a)^{1+1/a}\) yields
\[
 \mathbb E X(1-X)\ \ge\ \frac{1-a(1-2^{-1/a})}{4}
                         \ >\ \frac{1-\log 2}{4}.                       \tag{2}
\]
Because \(E_a=E_{a-1}e^{-2X/a}\), it suffices to prove \(\mathbb E e^{-2X/a}<a/(a+1)\).

For \(t=2/a\) the second derivative of \(e^{-tx}\) on \([0,1]\) is at least \(t^2e^{-t}\). Subtracting a quadratic with that curvature and using the endpoint chord therefore gives
\[
 \mathbb E e^{-tX}\ \le\ \frac{1+e^{-t}}{2}
                  -\frac{t^2e^{-t}}{2}\mathbb E X(1-X).
\]
The possible excess of the first term over \(a/(a+1)\) is at most
\[
 \frac1{3a^3}+\frac1{3a^4}-\frac1{a^3(a+1)}\ \le\ \frac1{3a^3},          \tag{3}
\]
by the Taylor polynomial through degree four for \(e^{-2/a}\), which is an upper bound. For \(a\ge4\), (2) and the elementary bounds \(e^{-1/2}>3/5\) and \(\log2<7/10\) make the subtracted deficit strictly greater than \(9/(100a^2)>1/(3a^3)\). For \(a=3\) the sharper first expression in (3) is \(7/972\); using \(e^{-2/3}>1/2\) gives a deficit greater than \(1/120>7/972\). The two exponential lower bounds follow from the cubic Taylor lower polynomial, and \(e^{7/10}>2\) follows already through the cubic term. For \(a=2\), the first bound of (2) is \((\sqrt2-1)/4>1/10\), so the deficit exceeds \(e^{-1}/20\), while \((1+e^{-1})/2-2/3<e^{-1}/20\) because \(e>27/10\) (its degree-four series sum already exceeds \(27/10\)). Finally \(m_1=1>1-e^{-2}=m_2\). This proves the exact coverage monotonicity.

## 2. A centered grid transform for all lattice gap lengths

Put \(k=a-1\ge1\), \(N=k+1/2\), \(z=(h+1/2)/N\), and define
\[
 \operatorname{Ein}(t)=\int_0^t\frac{1-e^{-v}}v\,dv,\quad
 G(t)=e^{-2\operatorname{Ein}(t)},\quad
 \chi_N(t)=\frac{t/(2N)}{\sinh(t/(2N))},\quad
 J_N(t)=\int_0^t\frac{e^{-v}(1-\chi_N(v))}{v}\,dv.
\]
At zero interpret these by continuity. The exact centered-grid identity is
\[
 g_{a;h}=\frac{2}{N^2}\int_0^\infty
      t\,e^{-zt}G(t)\,\chi_N(t)e^{-2J_N(t)}\,dt.                         \tag{4}
\]
For its derivation make \(u=e^{-t/N}\) in (1). Write
\(A_N(t)=N^{-1}\sum_{j=1}^k(1-e^{-t j/N})/(j/N)\), so \(E_k(u)=e^{-2A_N(t)}\).
With \(x=t/(2N)\) the geometric sum gives
\[
 A_N'(t)+\frac1{2N}
       =\frac1{2N}\coth x-\frac{e^{-t}}{2N\sinh x}.
\]
Therefore \(A_N(t)+t/(2N)-\operatorname{Ein}(t)=\log(\sinh x/x)+J_N(t)\): differentiate both sides and use zero values at zero. In (1), the factors \(e^{-(h+1)t/N}(1-e^{-t/N})\) equal \(e^{-zt-2x}\,2\sinh x\). After canceling \(e^{-2x}\) with the linear term in \(A_N\), \((2\sinh x)\chi_N^2=(t/N)\chi_N\), proving (4).

## 3. Pinsky's increasing empty-length weights

Integrating (1) by parts gives, for \(h\ge0\),
\[
 h g_{a;h}=2\int_0^1 u^h E_k(u)\,(2u^{k+1}-1)\,du .
\]
Thus the consecutive difference \((h+1)g_{a;h+1}-h g_{a;h}\) is the integral of \(2u^h (1-u)E_k(u)(1-2u^{k+1})\). The last factor has exactly one sign change, from positive to negative. If this integral is positive at \(h=k-1\), it stays positive at all \(0\le h\le k-1\): multiplying by \(u^{h-(k-1)}\), a decreasing function, gives a pointwise lower bound by multiplication by its value at the sign change after including the signed factor. For \(k=1\) the result is immediate. For \(k\ge2\) it therefore suffices to prove
\[
                    \frac{g_{a;k-1}}{g_{a;k}}<\frac{k}{k-1}.           \tag{5}
\]

Let \(\rho\) be the probability on \(t>0\) with density proportional to \(t e^{-t}G(t)\). At \(h=k\) we have \(z=1\). Formula (4) represents the ratio in (5) as \(\mathbb E_{\rho_N}e^{T/N}\), where \(\rho_N\) is the tilt of \(\rho\) by the positive decreasing factor \(\chi_N(t)e^{-2J_N(t)}\). A decreasing tilt reduces the expectation of an increasing function (use covariance of functions with opposite monotonicity). We prove \(\mathbb E_\rho e^{sT}<1/(1-s)\) for \(0<s<1\).

First \(\mathbb E_\rho e^{-T}<1/2\). With \(u=e^{-t}\) the unnormalized density becomes \(f(-\log u)\,du\) for \(f(t)=tG(t)\). For \(1/2<u<1\), set \(R(u)=\log[f(-\log(1-u))/f(-\log u)]\). Using \(f'(t)/f(t)=(2e^{-t}-1)/t\), one has
\[
 R'(u)=(2u-1)\left[\frac1{u(-\log u)}
                 -\frac1{(1-u)(-\log(1-u))}\right]>0.
\]
Indeed \(-q\log q+(1-q)\log(1-q)\) is strictly concave and vanishes at both endpoints of \(0\le q\le1/2\), so is positive inside. Since \(R(1/2)=0\), pairing \(u>1/2\) with \(1-u\) in the mean shows the claim. Next, integrating the derivative of \(t^{j+2}e^{-t}G(t)\) gives, for integers \(j\ge0\),
\[
 \mathbb E_\rho T^{j+1}
    =j\,\mathbb E_\rho T^j+2\,\mathbb E_\rho(T^je^{-T})
    <(j+1)\,\mathbb E_\rho T^j .
\]
The inequality uses opposite monotonicity of \(T^j\) and \(e^{-T}\), and the preceding strict bound. Hence \(\mathbb E_\rho T^j<j!\) for every \(j\ge1\). Summing the nonnegative Taylor series proves the stated moment-generating-function bound. Now \(N>k\) gives
\(\mathbb E_{\rho_N}e^{T/N}\le\mathbb E_\rho e^{T/N}<N/(N-1)<k/(k-1)\).
This proves (5) and the full empty-length-weight monotonicity.

## 4. Clay–Simányi length-weighted gaps

The raw gap index \(h\) is \(r-k\), because the center-to-center distance between occupied \(a=k+1\) blocks is \(a+h=r+1\). The density in Clay–Simányi's (2.10) is therefore \((a+h)g_{a;h}\); including or excluding the two boundary gaps, or shifting the interval length by \(O(k)\) at fixed \(k\), does not affect it. An integration by parts in (1) shows
\[
 D(k,k+h)=2\int_0^1 u^h E_k(u)[k-(k+1)u+2u^{k+1}]\,du.                \tag{6}
\]
The displayed polynomial takes its minimum at \(u=2^{-1/k}\), where it equals \(k(1-2^{-1/k})>0\). Thus (6) gives strict decrease and indeed \((-1)^j\Delta_h^jD>0\) at every \(h\ge0\) and \(j\ge1\) for this integral extension.

For exact local scaling, define \(F_*(s)=2(1+s)\int_0^\infty t e^{-st}G(t)\,dt\) for \(s>0\). Formula (4) gives, with \(z=(h+1/2)/N\in(0,1]\),
\[
 0\le F_*(z)-\frac{kD(k,k+h)}{1-1/(2N)}
       \ \le\ \frac{C}{N^2 z^2}.                                       \tag{7}
\]
Indeed \(0<\chi_N\le1\), \(1-\chi_N(t)\le C(t/N)^2\) for all \(t\), \(0\le J_N(t)\le C/N^2\), and \(G(t)\le C/(1+t)^2\). In the difference integral use \(t(t^2+1)/(1+t)^2\le t\) and \(\int_0^\infty t e^{-zt}dt=z^{-2}\). Consequently \(kD(k,k+\lfloor sk\rfloor)\to F_*(s)\) for \(0<s\le1\) and there is a uniform second-order error in (7) on every region \(z\ge\delta>0\). Also
\[
 F_*(s)=2\int_0^\infty e^{-st}G(t)(t-1+2e^{-t})\,dt
\]
by integration by parts. The weight \(t-1+2e^{-t}\) is strictly positive (its minimum equals \(\log2\)), so \(F_*\) is strictly decreasing and completely monotone. The estimate below bounds the total mass in \(h\le\delta k\) by \(C\delta(1+|\log\delta|)+o(1)\), which together with (7) gives the CDF \(F(s)=\int_0^s F_*(v)\,dv\), \(0\le s\le1\), in the source's normalization. This limit is consistent with the older continuum law and Pinsky's weak raw-gap convergence, rather than a new unweighted limit theorem.

For the largest gap, the exact identity \(g_{k+1;k}=e^{-2H_k}\), with \(H_k=\sum_{j=1}^k1/j\), is [Pinsky 2026, remark after Theorem 2](https://arxiv.org/pdf/2608.04730#page=4) and follows from \(((1-u)^2E_k)'=-2(1-u)u^kE_k\). Thus \(kD(k,2k)=k(2k+1)e^{-2H_k}\) strictly increases to \(F_*(1)=2e^{-2\gamma}\); the strict ratio follows immediately from \(\log(1+x)>2x/(2+x)\) for \(x>0\) applied to \(1/k\) and \(2/(2k+1)\). Harmonic-number expansion gives \(2e^{-2\gamma}(1-1/(2k)+O(k^{-2}))\). These endpoint facts are direct consequences of the prior formula, not a separate novelty claim.

## 5. Microscopic logarithmic law with the constant term

Write \(H_0=0\), \(B_k(u)=\sum_{j>k}u^j/j\), and
\[
 I_{k,h}=\int_0^1 \frac{u^h}{1-u}e^{-2B_k(u)}\,du.
\]
The first formula in (1) for the gaps now reads \(D(k,k+h)=2(k+h+1)e^{-2H_k}I_{k,h}\), since \(E_k(u)=e^{-2H_k}(1-u)^{-2}e^{-2B_k(u)}\). Subtracting \(I_{k,0}\) from \(I_{k,h}\) and using \(\int (1-u^h)/(1-u)\,du=H_h\) gives
\[
 I_{k,h}=I_{k,0}-H_h+R_{k,h},\qquad 0\le R_{k,h}\le \frac{2h}{k+1}. 
\]
Here \((1-u^h)/(1-u)\le h\), \(1-e^{-2B}\le2B\), and \(\int_0^1 B_k(u)\,du=\sum_{j>k}[j(j+1)]^{-1}=1/(k+1)\). Using \(t=k(1-u)\) gives
\[
 I_{k,0}-\log k\longrightarrow
 C_*:=\int_0^1\frac{e^{-2E_1(t)}}{t}\,dt
    +\int_1^\infty\frac{e^{-2E_1(t)}-1}{t}\,dt,\qquad
 E_1(t)=\int_t^\infty e^{-v}\,\frac{dv}{v}.
\]
For fixed \(t>0\), \(B_k(1-t/k)\to E_1(t)\) by Riemann sums. For \(t\in(0,1)\), \(B_k(u)\ge -\log(1-u)-H_k\) gives \(e^{-2B_k(1-t/k)}\le Ct^2\). For \(1\le t<k\), \(B_k(1-t/k)\le\sum_{j>k}e^{-tj/k}/j\le E_1(t)\) by the decreasing-function integral bound. These give dominated convergence on both pieces after subtracting \(\log k\).

In particular, uniformly whenever \(0\le h\le o(k)\),
\[
 kD(k,k+h)=2e^{-2\gamma}\,[\,\log k-H_h+C_*\,]+o(1).                    \tag{8}
\]
The factor \(k(k+h+1)e^{-2H_k}=e^{-2\gamma}(1+O((h+1)/k))\) does not spoil the absolute \(o(1)\), because \((h+1)\log(k/(h+1))/k=o(1)\) in this range. The same calculation gives \(kD(k,k+h)\le C[1+\log(k/(h+1))]\) for \(0\le h<k\) (and a bounded value at \(h=k\)). Summing over \(h\le\delta k\) and comparing the decreasing logarithm to its integral gives the CDF tightness at zero used above. Finally the continuum counterpart satisfies \(F_*(s)=2e^{-2\gamma}[\log(1/s)+C_*-\gamma]+o(1)\) as \(s\downarrow0\): insert \(\operatorname{Ein}(t)=\log t+\gamma+E_1(t)\) in its integral and split at \(t=1\); the only divergent term is \(E_1(s)=-\log s-\gamma+o(1)\). Thus (8) matches the continuum behavior when \(h\to\infty\) with \(h=o(k)\), and also resolves the genuinely discrete fixed-\(h\) layer.