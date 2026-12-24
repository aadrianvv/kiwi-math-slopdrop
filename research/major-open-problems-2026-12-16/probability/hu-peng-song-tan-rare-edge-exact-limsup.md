# The exact limsup constant for once-crossed edges

Let \(S\) be a simple symmetric random walk on \(\mathbb Z\), started at \(0\). Write \(A(n)\) for the number of unordered nearest-neighbor edges traversed exactly once by time \(n\), and \(V(n)\) for the number of sites visited exactly once, counting \(S_0\). Almost surely,
\[
\boxed{\displaystyle
 \limsup_{n\to\infty}\frac{A(n)}{(\log n)^2}
 =2\limsup_{n\to\infty}\frac{V(n)}{(\log n)^2}
 =\frac18.}
\]
The factor-two assertion follows from a predictable Bernoulli thinning at first-passage times. The numerical value then uses [Feng–Hao, Theorem 1.1](https://arxiv.org/pdf/2511.21602v2#page=2), which gives the site constant \(1/16\).

This answers the exact-value question in [Hu–Peng–Song–Tan, 2023 preprint, Remark 1.4(1)](https://arxiv.org/pdf/2310.16657v1#page=3) and both questions in [their 2026 revision, Remark 1.4](https://arxiv.org/pdf/2310.16657v2#page=3): the constants are unequal. [The published paper, Acta Math. Sci. 46 (2026), 2461–2479](https://link.springer.com/article/10.1007/s10473-026-0522-6), gives the interval \((1/32,1/2]\) in its abstract. [Major's 1988 Theorem 1](https://www.renyi.hu/~major/articles/random-walk.pdf#page=2) proved existence, positivity and finiteness for the site constant. The site value is not claimed here as new; a focused search did not locate the thinning relation or the exact edge value. The second question in the 2023 version was instead about asymmetric walks and is not addressed here.

## 1. First passage exposes the edge before its fair site mark

For integer \(x\), let \(T_x=\inf\{n\ge0:S_n=x\}\), which is finite almost surely. Fix \(x\ge1\). The segments between \(T_j\) and \(T_{j+1}\) for \(0\le j<x\), shifted to start at zero, are independent copies of the passage from 0 to 1 by the strong Markov property. Let \(D_j\) be the maximum depth below \(j\) of the segment \([T_j,T_{j+1}]\). Its mark \(B_j=1_{\{D_j=0\}}\) is Bernoulli \(1/2\), since \(D_j=0\) if and only if the first step after \(T_j\) is upward.

All edges crossed once by \(T_x\) lie between 0 and \(x\): every edge has traversal parity given by whether it separates the initial and terminal positions. For \(0\le j<x\), the first traversal of \([j,j+1]\) is at \(T_{j+1}\); it is its only traversal up to \(T_x\) if and only if \(j\) is avoided afterward. Thus its indicator is
\[
 I_j=1_{\{D_h<h-j\text{ for every }j<h<x\}},
 \qquad A(T_x)=\sum_{j=0}^{x-1} I_j.
\]
Site \(j\) is visited once by \(T_x\) if and only if both \(I_j=1\) and \(B_j=1\). Before \(T_j\) it was not visited; the entire first passage segment visits \(j\) only once exactly when it immediately moves up (on a first step down it must return before reaching \(j+1\)). The condition \(I_j=1\) then rules out later returns. This also handles \(j=0\), with \(T_0=0\). The endpoint \(x\) counts once. Outside \([0,x]\), only an extreme of the path can be a singleton, since any nonextreme outside the interval must be passed twice en route to and from a farther point. Hence
\[
 V(T_x)=\sum_{j=0}^{x-1} I_j B_j+O(1),
\]
where the deterministic absolute error is at most two, counting \(x\) and the possible negative minimum.

## 2. The predictable thinning survives the limsup

Reveal \(D_{x-1},D_{x-2},\ldots,D_0\) in that order. When \(D_j\) is to be revealed, \(I_j\) is already known and \(B_j\) is a fresh fair mark. Let
\[
 M_x=\sum_{j=0}^{x-1} I_j(B_j-\tfrac12),\qquad N_x=\sum_{j=0}^{x-1}I_j.
\]
For every real \(t\), the conditional moment generating factor for the \(j\)th summand is \(\cosh(t/2)^{I_j}\le \exp(t^2 I_j/8)\). Multiplying the corresponding conditional factors by iteration gives
\[
 \mathbb E\exp(t M_x-t^2N_x/8)\le 1.
\]
Fix \(\epsilon>0\), set \(b_x=(\log(x+2))^{3/2}\), and use \(t=\pm 4\epsilon\). Markov's inequality shows
\[
 \Pr\{|M_x|>\epsilon N_x+b_x\}\le 2\exp(-4\epsilon b_x).
\]
This is summable in \(x\). Apply Borel–Cantelli simultaneously for positive rational \(\epsilon\) and, by reflection, both signs of \(x\). Almost surely, for each such \(\epsilon\) and all sufficiently large \(|x|\),
\[
 (\tfrac12-\epsilon)A(T_x)-b_{|x|}-2
 \ \le V(T_x)\ \le
 (\tfrac12+\epsilon)A(T_x)+b_{|x|}+2.                 \tag{1}
\]
No independence of the events for different \(x\) is needed.

The limsup of either statistic over all times with denominator \((\log n)^2\) equals its limsup along the \(T_x\), \(|x|\to\infty\), with the same time denominator \((\log T_x)^2\). Indeed, if \(S_n=x\ne0\), then \(T_x\le n\), every edge or site between \(0\) and \(x\) has already been seen at \(T_x\), and its visit count cannot decrease. Parity excludes any once-crossed edge outside the interval, and at most the two extremes can be singleton sites outside. Thus \(A(n)\le A(T_x)\) and \(V(n)\le V(T_x)+2\). When \(|x|\) stays bounded, the counts are bounded by \(|x|\) and \(|x|+3\), respectively (also for \(x=0\)); this subsequence contributes zero. The opposite limsup inequalities use \(n=T_x\). In particular no estimate on the passage-time distribution is needed.

Finally \(T_x\ge|x|\), so \(b_{|x|}+2=o((\log T_x)^2)\). Divide (1) by the squared logarithm, take the two first-passage limsups, and let \(\epsilon\downarrow0\). The known finite site limsup already implies finiteness for edges by the left inequality with \(\epsilon<1/2\). This proves the factor two and hence the stated value.