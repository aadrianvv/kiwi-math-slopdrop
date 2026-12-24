# Interlaced mixing for regularly varying lattice jump energies

Research manuscript. Independently checked internally; not externally refereed.

## 1. Statement and exact relation to Bradley's questions

Let \(a_k>0\) for \(k\ge1\), with \(a_k\sim k^{-1-\alpha}\ell(k)\) as \(k\to\infty\), where \(\alpha>0\) and \(\ell\) is measurable, eventually positive and slowly varying at infinity. Consider the continuous spectral density
\[
          f(e^{it})=\sum_{k\ge1} a_k |1-e^{ikt}|^2 .
\]
Let \(r(n)\) be the past–future linear correlation at gap \(n\), and \(r^\ast(n)\) the supremum allowing arbitrary finite interlaced sets at distance at least \(n\), as in [Bradley 2005, (6.3), (6.5), (6.7)](https://arxiv.org/pdf/math/0511078#page=23). Define
\[
 M(R)=\sum_{1\le k\le R}k^2a_k,\qquad
 A(R)=\sum_{k\ge R}a_k
 \qquad (R\in\mathbb N).
\]

**Theorem.** In this family \(r^\ast(n)\to0\) if and only if \(\alpha\ge2\). If \(0<\alpha<2\), even \(\inf_n r(n)>0\). If \(\alpha\ge2\), the two correlations have the same order:
\[
     r(n)\asymp r^\ast(n)
         \asymp \sup_{R\in\mathbb N,\ R\ge n}\frac{R^2 A(R)}{M(R)} .
     \tag{1}
\]
The constants depend on the weight sequence, not the gap or the placement of the supports. For \(\alpha>2\) this is order \(n^{2-\alpha}\ell(n)\). For \(a_k=k^{-3}\), it is order \(1/\log n\).

This is a necessary-and-sufficient classification **within the displayed family** for [Bradley's 2005 Question 8](https://arxiv.org/pdf/math/0511078#page=26) and, by his equation (7.1), for [Question 9 on stationary Gaussian sequences](https://arxiv.org/pdf/math/0511078#page=29). It is not a classification for all spectral densities. The substance is the allowed zero at frequency zero, the critical case of a divergent second moment \(M\), and correlation control uniform over every interlacing. In particular \(f(t)\asymp t^2\log(1/|t|)\) for the \(k^{-3}\) example, so no polynomial \(p\) yields \(f/|p|^2\) continuous and strictly positive. An exact earlier treatment of this jump family was not found in targeted primary literature and public solution-index searches. See §5 for precise comparisons.

## 2. Linear energies and elementary regular variation

By Plancherel the quadratic form on finitely supported complex sequences is
\[
 Q(u)=\int_{\mathbb T} f|\widehat u|^2\,\frac{dt}{2\pi}
      =\sum_{k\ge1}a_k\sum_{i\in\mathbb Z}|u_{i+k}-u_i|^2 .
 \tag{2}
\]
Use the sesquilinear form \(Q(u,v)\) obtained by polarization. The interlaced coefficient is the supremum of \(|Q(u,v)|/\sqrt{Q(u)Q(v)}\) over nonzero \(u,v\) with supports at distance at least \(n\). The ordinary coefficient restricts one support to a left half-line and the other to a right half-line with that gap (translate the indices).

We use [Bingham–Goldie–Teugels, *Regular Variation*, §§1.2 and 1.5](https://www.cambridge.org/core/books/abs/regular-variation/karamata-theory/3AE606B1554DD31F5211C1FFE0F0B3C7): uniform convergence on compact ratios, Potter's bounds (Theorem 1.5.6), and Karamata's summation estimates (equivalently the integrals in Theorem 1.5.11 for step functions). They give \(A(R)\asymp R^{-\alpha}\ell(R)\), and \(M(R)\asymp R^{2-\alpha}\ell(R)\) for \(0<\alpha<2\). For \(\alpha>2\), \(M(R)\) tends to a finite positive limit. For \(\alpha=2\), \(M\) is slowly varying and \(\ell(R)/M(R)\to0\), even if \(M\) converges: on \([R/t,R]\) for each fixed \(t>1\), the contribution to \(M\) is asymptotic to \(\ell(R)\log t\), proving the ratio limit by \(t\to\infty\), and \(M(tR)-M(R)=O_t(\ell(R))\) then proves slow variation. In particular for \(\alpha\ge2\), as \(x\ge y\ge1\) range over integers,
\[
                M(x)/M(y)\le C_\epsilon(x/y)^\epsilon
                \qquad(\epsilon>0),
 \tag{3}
\]
including small \(y\) by increasing the constant, since \(M(y)>0\). The weights are quasi-decreasing: \(a_k\le C a_j\) whenever \(k\ge j\ge1\). This is also Potter's bound with an exponent strictly below \(1+\alpha\), covering the finitely many small \(j\) by positivity.

## 3. Regional Poincaré and a support-sensitive Hardy inequality

In this section \(\alpha\ge2\). For a finite interval of integers \(I\) of length \(N\ge2\), define \(Q_I(u)=\sum_{i<j,\ i,j\in I}a_{j-i}|u_i-u_j|^2\). We first prove the regional estimate
\[
             Q_I(u)\gtrsim \frac{M(N)}{N^2}
                                    \sum_{i\in I}|u_i-\bar u_I|^2 .
 \tag{4}
\]
Translate \(I=[0,D]\cap\mathbb Z\) with \(D=N-1\) and extend by reflection to a function \(U\) on \(\mathbb Z/(2D)\), with \(U_i=u_{\min(i,2D-i)}\) for \(0\le i<2D\). Its periodic jump form over steps \(1\le k\le D\) is at most \(C Q_I(u)\). Indeed the circular distance of any pair of preimages of distinct \(p,q\in[0,D]\) is at least \(|p-q|\), since the map \(i\mapsto\min(i,2D-i)\) is 1-Lipschitz for circular distance. Quasi-decreasing weights give the bound on each pair and multiplicity is at most eight, including the double orientation at distance \(D\). Pairs with identical image contribute zero.

At a nonzero torus Fourier frequency \(s\), put \(j=\min(s,2D-s)\), \(1\le j\le D\). The form eigenvalue is
\[
   2\sum_{k=1}^{D}a_k(1-\cos(\pi jk/D))
      \gtrsim (j/D)^2 M(\lfloor D/j\rfloor)\gtrsim M(D)/D^2.
\]
In the first bound use \(k\le\lfloor D/j\rfloor\) and \(1-\cos x\gtrsim x^2\) on \([0,\pi]\); in the second apply (3) with exponent one and \(D/\lfloor D/j\rfloor\le2j\). The variance of \(U\) is at least the variance of its restriction to \(I\), by the minimum-over-constants characterization. Finally \(M(D)\asymp M(N)\) by (3). This proves (4).

We next prove the one-sided Hardy estimate: for \(u_0=0\) and \(H\ge1\),
\[
          \sum_{i=1}^H \frac{M(i)}{i^2}|u_i|^2
                     \lesssim Q_{[0,H]\cap\mathbb Z}(u).
 \tag{5}
\]
The case \(H=1\) is exact. If \(H\ge2\), partition \([1,H]\) into full dyadic bands \([2^j,2^{j+1}-1]\) and merge a terminal partial band into the preceding full band (also merge if the terminal band is full). Write the resulting bands \(I_j\) indexed starting at \(j=0\), with \(|I_j|\asymp2^j\) and \(2^j\le i<4\cdot2^j\) on \(I_j\). Let \(m_j\) be the band mean and \(b_j=M(2^j)/2^j\). By (3) the left side of (5) is bounded by a constant times
\[
        \sum_j \frac{M(2^j)}{2^{2j}}\sum_{i\in I_j}|u_i-m_j|^2
                             +\sum_j b_j|m_j|^2 .
\]
The first term is controlled by (4) on the individual bands, with singleton variance zero. By (4) on \(I_j\cup I_{j+1}\), the variance between the two means, at least \(c2^j|m_{j+1}-m_j|^2\), gives
\[
          b_j|m_{j+1}-m_j|^2\lesssim Q_{I_j\cup I_{j+1}}(u).
\]
The same argument on \(\{0\}\cup I_0\), of bounded length, controls \(b_0|m_0|^2\), using \(u_0=0\). Each pair of sites is used a bounded number of times in these intervals. Finally (3) with exponent \(1/2\) gives \(b_j/b_i\lesssim 2^{-(j-i)/2}\) for \(j\ge i\). Define \(m_{-1}=0\); writing \(m_j=\sum_{i\le j}(m_i-m_{i-1})\) and applying the \(\ell^2\)-bound for convolution with the summable kernel \(2^{-h/4}\mathbf1_{h\ge0}\) shows
\[
            \sum_j b_j|m_j|^2\lesssim
                   \sum_j b_j|m_j-m_{j-1}|^2 .
\]
Neighboring \(b_j\)'s are comparable by monotonicity of \(M\) and (3). These estimates prove (5).

If \(S\subset\mathbb Z\) is finite, \(u\) is supported in \(S\), and \(d_S(i)=\operatorname{dist}(i,\mathbb Z\setminus S)\) for \(i\in S\), then
\[
           Q(u)\gtrsim\sum_{i\in S}\frac{M(d_S(i))}{d_S(i)^2}|u_i|^2.
 \tag{6}
\]
Apply (5) to the left and right halves of each maximal consecutive component of \(S\), using the zero just outside the corresponding end. Every index is treated from a nearest zero. The regional energies sum to at most a constant times \(Q(u)\): distinct augmented components share at most a zero endpoint, so no nonzero contributing pair is counted in different components.

## 4. Sharp correlation orders

Suppose the supports \(S,T\) of \(u,v\) are at distance at least \(n\). By expansion of (2), since the supports are disjoint,
\[
           Q(u,v)=-\sum_{i\in S,\ j\in T}a_{|i-j|} u_i\overline{v_j}.
\]
For each \(i\in S\), no point in \(T\) is inside or within \(n-1\) of the consecutive component containing \(i\). Thus every such \(|i-j|\ge n+d_S(i)-1\) and the absolute row sum is at most \(2A(n+d_S(i)-1)\). Define \(F(n)=\sup_{R\ge n}R^2A(R)/M(R)\). With \(d=d_S(i)\ge1\), \(x=n+d-1\ge d,n\), (3) with exponent one gives
\[
    A(x)\le F(n)M(x)/x^2
             \le C F(n) M(d)/d^2 .
\]
The same bound holds with \(S,T\) exchanged. Apply Cauchy–Schwarz to the nonnegative weights \(a_{|i-j|}\) and then (6) on the two supports. This proves \(|Q(u,v)|\le C F(n)\sqrt{Q(u)Q(v)}\), uniformly over all interlacings. For \(\alpha=2\), \(F(n)\to0\) by §2; for \(\alpha>2\), \(F(n)\asymp n^{2-\alpha}\ell(n)\) by Potter's bound.

For the converse at all \(\alpha>0\), take \(u^{(R)}_i=\varphi(i/R)\), \(v^{(R)}_i=\varphi(i/R-3)\) for a nonzero nonnegative smooth bump compactly supported in \((0,1)\). The supports lie on opposite sides of a single gap of at least \(R\). On the cross support the relevant distances are between \(2R\) and \(4R\); uniform convergence in regular variation and a positive lower bump on fixed subintervals give
\[
    |Q(u^{(R)},v^{(R)})|\gtrsim R^2 R^{-1-\alpha}\ell(R)
                                  \asymp R A(R).
\]
By Lipschitz continuity, boundedness, and support of the bump,
\(\sum_i|u^{(R)}_{i+k}-u^{(R)}_i|^2\lesssim R\min(1,(k/R)^2)\).
Hence \(Q(u^{(R)}),Q(v^{(R)})\lesssim M(R)/R+R A(R)\).
If \(0<\alpha<2\) the ratio is bounded below by a positive constant, uniformly at large \(R\). If \(\alpha\ge2\), \(R^2A(R)\lesssim M(R)\), and the ratio is bounded below by \(cR^2A(R)/M(R)\). Since this is a past–future witness for every \(R\ge n\), take the supremum to get (1). This also proves that interlaced mixing does not occur in the subcritical range.

## 5. What is not a prior special case

* At \(\alpha>2\), \(f/|1-e^{it}|^2\) is a continuous positive function by uniform convergence of \(\sum a_k|1+e^{it}+\cdots+e^{i(k-1)t}|^2\). The same is true at \(\alpha=2\) when \(M(\infty)<\infty\). In those cases qualitative mixing already follows by finite filtering from the continuous positive spectral-density theorem [Bradley §6.5, Theorem 6.5, crediting Moore and Rosenblatt](https://arxiv.org/pdf/math/0511078#page=25). Here (1) gives correlation order as well.
* For \(\alpha=2\) with divergent \(M\), \(f(e^{it})\asymp t^2M(\lfloor 1/|t|\rfloor)\) for small nonzero \(t\), by splitting the sum in (2) at \(1/|t|\) and using \(R^2A(R)=o(M(R))\). The quotient by \(|1-e^{it}|^2\) is unbounded, whereas \(f\to0\). This is not the continuous positive quotient case. More generally a different order of vanishing of a polynomial at \(1\) cannot yield a continuous positive quotient either.
* [Bradley §6.2](https://arxiv.org/pdf/math/0511078#page=23) credits Utev's sufficient condition \(\sum_j r(2^j)<\infty\). This sufficient condition does not cover the divergent-\(M\) critical case. In fact (1) gives \(r(2^j)\gtrsim\ell(2^j)/M(2^j)\); for large \(j\), \(M(2^{j+1})-M(2^j)\sim(\log2)\ell(2^j)\) and their ratios to \(M(2^j)\) tend to zero. Thus the lower bounds have divergent sum by comparison with the telescoping logarithms of \(M(2^j)\). In particular \(a_k=k^{-3}\) is outside Utev's sufficient hypothesis. This does not contradict it.
* In the Gaussian case the equality of maximal and linear correlations for the two restrictions is exactly [Bradley (7.1), based on Kolmogorov–Rozanov](https://arxiv.org/pdf/math/0511078#page=28); with an absolutely continuous even nonnegative spectral density these apply to the resulting real stationary Gaussian sequence. The proof of (1) itself is linear, so it applies to any centered weakly stationary process with the displayed density.
