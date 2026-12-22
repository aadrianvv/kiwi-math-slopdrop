# All-order extension of the low-digit dispersion theorem
Companion to the [order-two theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/erdos-turan/erdos-turan-digit-hereditary.md). The same residue-scale argument applies at every fixed order.

Fix \(p\ge2\), an integer \(h\ge2\), and a nonempty set \(A\subseteq\mathbb N_0\). Assume \(|\pi_j(A)|\le L|A\cap[0,p^j-1]|\), \(L\ge1\), for all sufficiently large \(j\), where \(\pi_j\) reduces modulo \(p^j\). The hypothesis includes closure under low-digit truncation. Write \(r_{A,h}(n)\) for the number of ordered \(h\)-tuples in \(A^h\) with ordinary sum \(n\). Define
\[
   \kappa_{p,h}=(1-p^{-(1-1/h)})^{-h},\quad K_h=hL^h\kappa_{p,h},\quad
   G_m=\max_{0\le n\le h(p^m-1)}r_{A,h}(n).
\]
If \(A\) is an asymptotic \(h\)-basis, or more generally \(|A\cap[0,x]|\gg_A x^{1/h}\), then
\[
 \sum_{j\le m}G_j^{-1}\le K_h\log m+O_A(1),\qquad
 \limsup_{n\to\infty}\frac{r_{A,h}(n)}{\log n}\ge \frac{1}{K_h\log p}.
\]
In the sum one may omit finitely many initial levels where \(G_j=0\). If \(r_{A,h}\le G<\infty\) with no coverage assumption, then
\[
 |A\cap[0,x]|\ll_{A,p,L,G,h} x^{1/h-\delta},\qquad
        \delta=\frac{-\log(1-1/(K_hG))}{h\log p}>0 .
\]

**Proof.** For nonempty \(B\subseteq\mathbb Z/p^m\mathbb Z\) and its probability \(\mu\), write \(D_i\) for the characters factoring modulo \(p^i\), \(D_{-1}=\varnothing\), \(b_i=\sum_{\gamma\in D_i\setminus D_{i-1}}|\widehat\mu(\gamma)|^{2h}\), and \(F_j=\sum_{\gamma\in D_j}|\widehat\mu(\gamma)|^2\). Parseval and Cauchy give \(F_j\ge p^j/|\pi_j(B)|\). On shell \(i\) Hölder gives a bound \(p^{i(1-1/h)}b_i^{1/h}\) on the sum of squared coefficients. Hence
\[
 \frac{p^{j/h}}{|\pi_j(B)|}\le p^{-j(1-1/h)}F_j
      \le\sum_{i\le j}p^{-(j-i)(1-1/h)} b_i^{1/h}.
\]
The last one-sided convolution has \(\ell^h\) norm at most \((1-p^{-(1-1/h)})^{-1}\) by the triangle inequality for shifts. Plancherel for \(\mu^{*h}\) therefore gives
\[
            \sum_{j=0}^m \frac{p^j}{|\pi_j(B)|^h}
       \le \kappa_{p,h}\,\frac{p^m\sum_z r_{B,h}(z)^2}{|B|^{2h}}.       \tag{1}
\]
Here the counts on the right are cyclic. For \(B=A_m=A\cap[0,p^m-1]\), every modular solution lifts to an ordinary tuple with one of at most \(h\) sums in its residue, since the sum lies in \([0,h(p^m-1)]\). Thus \(r_{B,h}\le hG_m\), so the terminal factor in (1) is at most \(hG_m p^m/|A_m|^h\). For earlier \(j\) use \(|\pi_j(B)|\le L|A_j|\). With \(a_j=|A_j|^h/p^j\) and \(S_m=\sum_{j\ge j_0}^m a_j^{-1}\) starting once the hypothesis holds, we have \(a_mS_m\le K_hG_m\). For \(m>j_0\) it follows that
\[
         \log S_m-\log S_{m-1}\ \ge\frac{S_m-S_{m-1}}{S_m}
             \ \ge \frac{1}{K_hG_m}.
\]
The density hypothesis makes \(S_m=O_A(m)\); a basis implies that density because all sums \(N_0\le n<p^m\) use \(h\) nonnegative summands in \(A_m\). Telescoping gives the reciprocal cap bound. If \(\limsup_mG_m/m<1/K_h\), a harmonic sum contradicts it. On an infinite sequence attaining the limsup bound, a maximizing actual integer \(n_m\) tends to infinity and \(\log n_m\le m\log p+\log h\), proving the claim. With a uniform cap and no density hypothesis, the inequality \(S_m\ge S_{m-1}(1-1/(K_hG))^{-1}\) gives \(a_m\ll (1-1/(K_hG))^m\); take \(h\)-th roots and compare \(x\) to the next power of \(p\).

The proof uses identical summand sets with coefficient one. It does not transfer to arbitrary weighted linear forms, where the required Fourier product is not the pure \(2h\)-th power of one coefficient. 
