# Exact \(L^p\) criterion for densities of Galton–Watson conductances

Independently checked companion to [the Galton–Watson conductance theorem](lyons-pemantle-peres-galton-watson-conductance-density.md). No new claim to priority on the original absolute-continuity question is intended.

## 1. Statement

Consider a nonconstant supercritical Galton–Watson offspring law of finite mean on the nonnegative integers, with unit edge resistances. Condition on survival and let \(N\) be the number of children retained in the infinite skeleton (the original offspring if there are no leaves). Let \(C\) be effective conductance to infinity, \(R=1/C\), and \(\gamma=C/(1+C)\). Put \(p_1=\Pr(N=1)\) and, for integers \(j\ge1\),
\[
 Q_j=\Pr\bigl(j^2\le N<(j+1)^2,\ N\ge2\bigr).
\]
For every \(1\le p\le\infty\), with \(1/\infty=0\),
\[
\boxed{
 f_{\gamma}\in L^p\quad\Longleftrightarrow\quad f_R\in L^p
 \quad\Longleftrightarrow\quad
 (j^{3(1-1/p)}Q_j)_{j\ge1}\in\ell^p.
} \tag{1}
\]
If \(p_1>0\) the same criterion holds for \(f_C\); if \(p_1=0\) the density \(f_C\) is always bounded. This implies \(L^3\) for all three densities under just the finite first moment. More generally if \(\mathbb E N^r<\infty\), \(1\le r<3/2\), the largest universal exponent is \(3/(3-2r)\), and the \(3/2\) moment suffices for \(L^\infty\). All these universal exponents are sharp simultaneously for the three variables in the class allowing unary vertices.

The underlying question is [Lyons–Pemantle–Peres, 1997, Question 4.1](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=14). We use the companion absolute-continuity theorem only for its \(L^2\) conclusion, proved there using [Li's chart Fourier decay theorem](https://arxiv.org/pdf/1811.06484#page=4); the proof below after that input is elementary convolution and local-limit analysis. [Perlin, 2001, thesis Chapter 1](https://hdl.handle.net/1721.1/8673) previously obtained bounded density for bounded offspring always at least two; see [Lyons–Peres's summary](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=605). Targeted searches for sharp \(L^p\) or an offspring moment/shape criterion for this density found no earlier such theorem.

## 2. Uniform local densities of child sums

After thinning the finite branches as in the companion, work without leaves. Let \(X=\gamma\), of law \(\mu\) supported in \([0,1]\), with \(a=\mathbb EX>0\) and \(\sigma^2=\operatorname{Var}X>0\). The companion gives a density in \(L^2\), hence its characteristic function \(\varphi(\xi)=\mathbb Ee^{i\xi X}\) is in \(L^2\). Absolute continuity gives \(|\varphi(\xi)|<1\) for every \(\xi\ne0\), and the Riemann–Lebesgue lemma gives \(\varphi(\xi)\to0\) at infinity. At zero there is \(c>0\) such that \(|\varphi(\xi)|\le e^{-c\xi^2}\) for \(|\xi|\le\delta\), since the variance is strictly positive. Consequently the densities \(g_k\) of \(\mu^{*k}\) for \(k\ge2\) have continuous versions with
\[
 \|g_k\|_\infty\le(2\pi)^{-1}\|\varphi^k\|_1\le A/\sqrt{k}. \tag{2}
\]
Indeed split near zero as above and outside it use \(|\varphi|^{k-2}\le\rho^{k-2}\) with \(\rho<1\), integrating the two remaining factors in \(L^2\).

For each fixed \(B<\infty\), there is \(c_B>0\) so that for large \(k\),
\[
 g_k(s)\ge c_B/\sqrt{k}\qquad(|s-ak|\le B\sqrt{k}). \tag{3}
\]
For completeness, on the centered rescaled Fourier side \((e^{-ia\xi/\sqrt{k}}\varphi(\xi/\sqrt{k}))^k\) tends to \(e^{-\sigma^2\xi^2/2}\), in \(L^1(d\xi)\): in \(|\xi|\le\delta\sqrt{k}\) use the preceding Gaussian bound and the expansion at zero, and outside it use \(\sqrt{k}\rho^{k-2}\|\varphi\|_2^2\). Fourier inversion gives uniform convergence of \(\sqrt{k}\,g_k(ak+\sqrt{k}\,z)\) on the real line to the Gaussian density, proving (3).

There is also the global upper bound for \(k\ge4\)
\[
 g_k(s)\le A k^{-1/2}\exp[-c(s-ak)^2/k]. \tag{4}
\]
Split \(k=k_1+k_2\) into two integers within one of each other. In the convolution integral, with \(d=|s-ak|\), either \(|u-ak_1|\ge d/2\) or \(|s-u-ak_2|\ge d/2\). On each piece bound the other density by (2) and integrate the tail density; Hoeffding's inequality for independent \([0,1]\) variables gives (4), also if \(d=0\) upon enlarging \(A\).

## 3. Square-root offspring blocks and the criterion

Let
\[
 g(s)=\sum_{k\ge2}\Pr(N=k)g_k(s),\qquad J_j=[aj^2,a(j+1)^2).
\]
This is a bounded density of total mass \(1-p_1\), not necessarily normalized. Formula (3) with e.g. \(B=4a\) gives \(g(s)\ge c Q_j/j\) throughout \(J_j\) for all sufficiently large \(j\): if \(k\) is in its offspring block, \(|s-ak|\le a(2j+1)\le 3a\sqrt{k}\). Formula (4) gives, for \(s\in J_j\) at large \(j\),
\[
 g(s)\le A\sum_{i\ge1}(Q_i/i)e^{-c(i-j)^2}. \tag{5}
\]
For \(|i-j|\ge2\), the distance between the scaled square intervals is at least \(c_a |i-j|\,i\) (the exact difference between endpoint squares factors into their difference and sum), and \(k\le(i+1)^2\) in block \(i\). For \(|i-j|\le1\) use (2). The exceptions \(k=2,3\) vanish at all large \(s\) by their compact supports. Constants and omitted finite bins have no effect on integrability.

Pushing \(g(s)ds\) by \(s\mapsto1/s\) or by \(s\mapsto s/(1+s)\) changes the \(p\)-th power of the \(L^p\) norm, \(p<\infty\), to \(\int |g(s)|^p s^{2(p-1)}ds\) or \(\int |g(s)|^p(1+s)^{2(p-1)}ds\), respectively. For \(p=\infty\) use \(\operatorname*{ess\,sup} s^2|g(s)|\) or \(\operatorname*{ess\,sup}(1+s)^2|g(s)|\). Boundedness of \(g\) handles bounded \(s\) in both cases. At large \(s\in J_j\), the norm multiplier is comparable to \(j^{4(1-1/p)}\) and the interval length to \(j\). The lower bound above therefore implies necessity of the sequence criterion in (1). For sufficiency use (5); the upper bound per block after taking a \(p\)-th root (or the essential supremum at \(p=\infty\)) is a constant times
\[
 j^{4-3/p}\sum_i (Q_i/i)e^{-c(i-j)^2}
  =\sum_i \bigl(i^{3(1-1/p)}Q_i\bigr)(j/i)^{4-3/p}e^{-c(i-j)^2}.
\]
Since \(j/i\le1+|i-j|\), the last expression is bounded by convolution with a fixed summable sequence. Discrete Young proves sufficiency at every \(p\), including \(1,\infty\).

The initial run of \(\ell\) unary vertices contributes weight \(p_1^\ell\) to this same subprobability split density pushed by the following maps:
\[
 R:\ s\mapsto\ell+1/s,\qquad
 \gamma:\ s\mapsto s/[1+(\ell+1)s],\qquad
 C:\ s\mapsto s/(1+\ell s).
\]
The \(R\)-map just translates its base density. The \(\gamma\)-map multiplies the norm relative to its \(\ell=0\) map by at most \((\ell+1)^{2(1-1/p)}\), as seen from the displayed weights. For \(C\), the \(\ell=0\) term is \(g\) itself and is in all \(L^p\); for \(\ell\ge1\) compare its weight to \(\ell^{2(1-1/p)}\) times that for \(s/(1+s)\). All these factors are summable against \(p_1^\ell\). Necessity follows by retaining the single positive component \(\ell=0\) for \(R,\gamma\), and \(\ell=1\) for \(C\) when \(p_1>0\). If \(p_1=0\), there are no other terms and \(f_C=g\).

## 4. Moment consequences and sharpness

The moment \(\mathbb EN^r<\infty\) gives \(\sum_j j^{2r}Q_j<\infty\). When \(3(1-1/p)\le2r\) this suffices by (1), including \(p=\infty\) for \(r=3/2\). For extinction, \(N\) is a binomial thinning of the original offspring conditioned to be positive, so a finite moment for the original offspring implies the same moment for \(N\).

For any \(1\le r<3/2\) choose \(k_i=(2^{2^i})^2\) for \(i\ge1\), set \(p_1=1/2\), give \(k_i\) probability \(c/(i^2 k_i^r)\), and put the remaining positive probability at 2, choosing a fixed \(c>0\) small enough. This is a no-extinction nonconstant supercritical law with finite \(r\)-moment. The possible extra mass in each block is harmless; at \(j_i=\sqrt{k_i}\),
\[
 j_i^{3(1-1/p)}Q_{j_i}
 \ge c\, k_i^{\frac32(1-1/p)-r}/i^2 \longrightarrow\infty
 \quad \text{for every }p>3/(3-2r).
\]
This failure of the same sequence criterion gives the claimed simultaneous sharpness. In particular \(r=1\) gives a single finite-mean law whose three densities are in \(L^3\) but in no \(L^p\) with \(p>3\).