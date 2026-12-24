# The Honzl–Rataj planar Wiener-sausage boundary conjecture, with all logarithmic orders

**Research draft, 19 December 2026.** [Honzl–Rataj (2012), immediately after Corollary 4.1 on printed p. 73](https://dml.cz/bitstream/handle/10338.dmlcz/142041/CzechMathJ_62-2012-1_5.pdf#page=8) conjecture almost surely that the boundary length of the planar Wiener sausage is asymptotic to \(\pi/[r\log^2(1/r)]\). This is true. In fact, all orders of the classical Le Gall random **volume** expansion transfer to the boundary, with differentiated coefficients. This gives a planar fluctuation result in the [Spodarev 2009 surface-area question](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.110/mitarbeiter/spodarev/publications/folien_Lviv.pdf#page=35), complementary to the [Gaussian result for \(d\ge4\)](../s0185-wiener-sausage-surface-clt/spodarev-wiener-sausage-surface-area-gaussian-fluctuations.md). The three-dimensional fluctuation law and lower intrinsic volumes are not addressed here.

## 1. Statement

Let \(B\) be standard planar Brownian motion on \([0,1]\), \(K_r=B[0,1]+\overline B(0,r)\), \(V(r)=|K_r|\), \(S(r)=\mathcal H^1(\partial K_r)\), \(\ell=\log(1/r)\). Use the renormalized self-intersection local times \(\gamma_j=\gamma_j(1,B)\) in the normalization of [Bass–Rosen (2005), (1.4)–(1.5), printed p. 1857](https://www.math.csi.cuny.edu/~rosen/76-asip-range.pdf#page=2), with \(\gamma_1=1\), and the deterministic constant \(c\) in the same page's quotation of Le Gall's volume expansion. Set \(g(r)=\ell/\pi+c\).

Almost surely, simultaneously for each integer \(m\ge2\), through all positive radii tending to zero,
\[
  S(r)=\frac{1}{\pi r}\sum_{j=1}^{m-1}(-1)^{j+1}j\,\gamma_j\,g(r)^{-j-1}
         +o\bigl(r^{-1}\ell^{-m}\bigr).                                     \tag{1}
\]
In particular, \(r\ell^2 S(r)\to\pi\) almost surely (also in \(L^2\)), and
\[
  r\ell^3\left(S(r)-\frac{\pi}{r\ell^2}\right)
                 \longrightarrow -2\pi^2(c+\gamma_2)\quad\text{a.s.}       \tag{2}
\]
One can remove the deterministic shift by centering at \(1/(\pi r g(r)^2)\) instead; in the normalization \(r g(r)^3\) the limit is then \(-2\gamma_2/\pi\). Thus the first random boundary correction is the order-two renormalized self-intersection local time on the same Brownian path.

The deep probabilistic input is [Le Gall, *Wiener sausage and self-intersection local times*, JFA 88 (1990), 299–341](https://doi.org/10.1016/0022-1236(90)90108-W). Bass–Rosen's introduction records its all-order almost-sure expansion for volume on \(r=n^{-1/2}\), on one fixed Brownian path. The second-order statement in both a.s. and \(L^2\) forms is given explicitly as Le Gall's Theorem 5.2 in [Guillaume, *Strong laws for the holes of the planar Wiener sausage*, §2.2 input (III)](https://arxiv.org/pdf/2612.16369#page=7). Guillaume's result concerns holes, not the boundary-length derivative. [Rataj–Winter (2010), §5](https://arxiv.org/pdf/0905.3279#page=18) give the leading mean equivalent and weaker almost-sure bounds for planar boundary length. Honzl–Rataj's example shows why just the leading volume equivalent is insufficient for the conjecture. The additional step here is an all-order moving-secant transfer, not a new computation of the local-time coefficients.

## 2. Pathwise volume interpolation and area envelopes at every radius

Outside one null event, for every integer \(k\ge1\),
\[
 V(r_n)=P_k(r_n)+o(\ell(r_n)^{-k}),\qquad
 r_n=n^{-1/2},\qquad
 P_k(r)=\sum_{j=1}^k(-1)^{j+1}\gamma_j\,g(r)^{-j}.                            \tag{3}
\]
The sign and constant are those displayed in the introduction of Bass–Rosen. To extend (3) to all radii, take \(r\in[r_{n+1},r_n]\). The monotone volume is between its endpoint values. Across this interval the change of \(\ell\) is \(O(n^{-1})\), and the derivative of \(P_k\) in the \(\ell\)-variable is \(O_B(\ell^{-2})\). The endpoint changes of \(P_k\) are therefore \(o(\ell^{-k})\) for any fixed \(k\). The error in (3) consequently holds along all radii. Intersect the countably many probability-one events for \(k\).

For every bounded compact carrier in \(\mathbb R^2\) its parallel volume \(V\) is a Kneser function of order two. It is locally absolutely continuous, \(V'_+(r)/r\) is nonincreasing, and the left derivative is the limit from below of the right derivative. Crucially, for the topological boundary,
\[
                  V'_+(r)\le \mathcal H^1(\partial K_r)\le V'_-(r)
                  \qquad\text{at every }r>0,                               \tag{4}
\]
including critical radii. These are [Honzl–Rataj, Propositions 2.2–2.4](https://dml.cz/bitstream/handle/10338.dmlcz/142041/CzechMathJ_62-2012-1_5.pdf#page=4), with (4) in their Proposition 2.4 on the next PDF page; see also [Rataj–Winter, Corollary 2.5](https://arxiv.org/pdf/0905.3279#page=5).

For any \(h>0\), monotonicity of the normalized derivatives gives
\[
 \frac{2[V(re^h)-V(r)]}{r(e^{2h}-1)}
       \ \le\ V'_+(r)\ \le\ S(r)\ \le\ V'_-(r)\
       \le\frac{2[V(r)-V(re^{-h})]}{r(1-e^{-2h})}.                           \tag{5}
\]
For example, integrate \(V'(s)\le (s/r)V'_+(r)\) for \(r<s<re^h\), and \(V'(s)\ge (s/r)V'_-(r)\) for \(re^{-h}<s<r\). Thus no exceptional radii are lost and no direct differentiation of a stochastic asymptotic is presumed.

## 3. Shrinking secants and the planar limit

For fixed \(m\ge2\), choose \(h=\ell^{-m}\), and use the volume expansion (3) with \(k=2m\) at all three radii in (5). Each contribution of an expansion remainder to either secant is \(o(\ell^{-k})/(rh)=o(r^{-1}\ell^{-m})\). The two normalized secants of the smooth function \(P_k\) differ from \(P_k'(r)\) by \(O_B(h/(r\ell^2))=o(r^{-1}\ell^{-m})\). Indeed, in the \(\ell\)-variable the first two derivatives are \(O_B(\ell^{-2})\) and \(O_B(\ell^{-3})\), while \((e^{2h}-1)/(2h)\) and \((1-e^{-2h})/(2h)\) are \(1+O(h)\). Since \(g'(r)=-1/(\pi r)\), the derivative of \(P_k\) is exactly the differentiated sum in (1), with terms \(j\ge m\) absorbed into its error. Formula (5) now proves (1), and expanding \(g(r)=\ell/\pi+c\) in the first two terms proves (2).

The \(L^2\) leading equivalent alone can be derived from Le Gall's second-order \(L^2\) volume expansion without higher-order \(L^2\) inputs. For each fixed \(h>0\), that expansion gives
\[
\begin{split}
 \ell^2[V(re^h)-V(r)] &\longrightarrow \pi h,\\
 \ell^2[V(r)-V(re^{-h})] &\longrightarrow \pi h
\end{split}
\qquad\text{in }L^2.
\]
The same random second-order volume coefficient appears at both arguments and cancels. Multiplying (5) by \(r\ell^2\) encloses \(r\ell^2 S(r)\) between variables of \(L^2\) limits \(2\pi h/(e^{2h}-1)\) and \(2\pi h/(1-e^{-2h})\). The \(L^2\) norms of its positive and negative deviations from \(\pi\) have limsups bounded by the respective deviations of these deterministic limits. Let \(h\downarrow0\) to obtain the asserted \(L^2\) convergence. The all-order claims and (2) above are almost-sure statements and do not require higher-order \(L^2\) remainders.
