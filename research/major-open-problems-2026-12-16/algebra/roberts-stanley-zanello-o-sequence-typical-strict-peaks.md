# Typical \(O\)-sequences have many microscopic strict extrema

Same package as [the logarithmic length census](roberts-stanley-zanello-o-sequence-count-sharp-logarithmic-asymptotic.md) and [the typical limit shape](roberts-stanley-zanello-o-sequence-typical-limit-shape.md). Use the uniform measure on numerical \(O\)-sequences \(h\) of mass \(n=\sum_i h_i\), and continue \(h\) by zeros. Let \(P^+(h)\) count indices \(i\ge1\) with \(h_{i-1}<h_i>h_{i+1}\) and \(P^-(h)\) those with \(h_{i-1}>h_i<h_{i+1}\).

**Theorem.** Both \(P^+(h)/\sqrt n\) and \(P^-(h)/\sqrt n\) converge in probability to the same positive constant
\[
 c_{\rm ext}=\frac2\pi\sum_{k\ge1}
    \int_{k/(k+1)}^{(k+2)/(k+3)}(z^k-z^{2k})\,dz.
\tag{1}
\]
The failure probability for each fixed positive error is \(\exp(-\Omega(\sqrt n))\). In particular the unimodal fraction is \(\exp(-\Theta(\sqrt n))\). This need not contradict the decreasing macroscopic limit shape: the extrema of (1) count changes at single degrees. This total-mass regime is distinct from fixing socle degree and type while increasing codimension.

Use \(\beta=\pi/(2\sqrt n)\), \(x_k^*=\log((k+2)/k)\), and let \(b_k\) be the late Macaulay breakpoints. By the strict variational gap in the shape proof, profiles whose rescaled breakpoints are outside any fixed \(\ell^2\)-neighborhood of \(x^*\) contribute only an exponentially small fraction. Conditional on the fixed prefix and breakpoints, use the auxiliary Boltzmann partition law; exact-mass bounds follow from the same weighted-count transfer as in the shape proof. In particular any conditional error bounded by \(\exp(-c/\beta)\), uniformly over these nearby profiles, continues to have exponential failure probability under the uniform exact-mass law.

## Fixed positive slope

On a plateau \(k\ge1\) of length \(l=b_k-b_{k+1}\), write the consecutive residuals as \(a_1\ge\cdots\ge a_l\). The occupied sites \(s_j=j+a_{l+1-j}\) increase with \(j\). A degree \(i\) in the plateau corresponds to increasing-order site number \(j=b_k-i\). If its two degree neighbors are in the same plateau, the preceding degree increment is \(k+1-(s_{j+1}-s_j)\), and its following increment is \(k+1-(s_j-s_{j-1})\); this uses \(B_{i+1}(k)-B_i(k)=k\). A strict maximum is therefore an occupied site with another occupied site among its next \(k\) sites to the right, but none among its first \(k+1\) sites to the left. For a strict minimum reflect the two requirements. Discarding the first and last occupied sites and the at most \(2(k+1)\) ambient sites near the two ends of the rectangle changes each count by at most \(2k+4\).

As in the shape proof, generate the occupied sites by independent Bernoulli variables conditioned on their total \(l\). Their limiting occupation probability at rescaled location \(u\in[0,x_k^*]\) is \(p(u)=e^{-u}/(k+e^{-u})\). For any fixed \(k\), for endpoints in sufficiently small neighborhoods of their limits, the unconditional pattern expectations divided by \(1/\beta\) are as close as desired to
\[
 \int_0^{x_k^*} p(u)\,[1-(1-p(u))^k]\,(1-p(u))^{k+1}\,du.
\tag{2}
\]
Indeed the disjoint left and right tests are independent given the center, the probabilities vary by \(O_k(\beta)\) over the bounded window, and the Riemann sums are uniform as the endpoint parameters approach their limits. The reflected pattern has the same limit. Each Bernoulli coordinate can change the total pattern count by at most \(2k+3\), so the bounded-differences inequality gives failure probability \(\exp(-c_k/\beta)\) for any fixed tolerance in the rescaled count. The conditioning probability is \(\exp(-o(1/\beta))\) uniformly as proved in the shape note; dividing by it preserves exponential failure. In (2), put \(z=1-p(u)\), so \(dz=z p(u)\,du\); its two endpoints are \(k/(k+1)\) and \((k+2)/(k+3)\). This yields the summand in (1).

## All slopes and unimodality

For each finite \(J\), the argument applies simultaneously on plateaus \(1,\ldots,J\), with at most \(O(J)\) possibly missed extrema at their index boundaries. The zero-slope tail is nonincreasing and contributes at most its boundary. Below the start of plateau \(J\) (where the remaining positive slopes can be larger), the total number of indices is at most \(b_{J+1}\), so their rescaled contribution is at most \(\beta b_{J+1}\), which is close to \(x_{J+1}^*\) with exponentially small failure. The skipped early prefix is included in this bound since \(\beta m\to0\). Each summand in (1) is bounded by the plateau length \(x_k^*-x_{k+1}^*\) (the integration after change of variables counts occupied sites and the independent tests have probability at most one). Thus the theoretical omitted sum is also at most \(x_{J+1}^*\). Choose \(J\) large for a given error, then choose small endpoint neighborhoods and use the exact-mass transfer. This proves convergence and the claimed exponential error, since \(\beta\sqrt n=\pi/2\).

The limiting constant is strictly positive by the first integrand. A unimodal sequence has at most one strict maximum, so the unimodal probability is at most \(\exp(-c\sqrt n)\). In the other direction, the \(p(n-1)\) weakly decreasing positive tails of weight \(n-1\) are valid unimodal vectors when preceded by \(1\), as observed already by [Stanley–Zanello, Theorem 1](https://arxiv.org/pdf/1810.07326#page=2). Their classical partition asymptotic and \(\log L(n)\sim\pi\sqrt n\) give the lower bound \(\exp(-(\pi-\pi\sqrt{2/3}+o(1))\sqrt n)\). No exact exponential constant for the unimodal fraction is asserted.

[Related 2026 work of Cioffi–Guida–Pirozzi](https://arxiv.org/abs/2604.10354) studies successive ratios in a Cesàro sense and finite numerical growth. No conclusion about convergence of the individual successive ratios is needed here.
