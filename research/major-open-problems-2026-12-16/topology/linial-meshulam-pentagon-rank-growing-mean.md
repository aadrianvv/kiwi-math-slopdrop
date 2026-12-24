# Actual torsion rank in a growing-mean near-terminal pentagon regime

Fix \(d\ge3\), let \(a=(d-2)/5\), and choose any fixed
\[
           0<\varepsilon<\min\{a/20,1/20\}.
\]
In the independent uniform-clock Linial–Meshulam process put \(b_0=(a-\varepsilon)\log n\). Let \(P_n(p)\) count the protected pentagon sites of the [terminal theorem](linial-meshulam-last-torsion-all-d.md), and write
\[
 \lambda_n(p)=\frac{(n)_{d+3}}{10(d-2)!}
                    p^5(1-p)^{5(n-d)-10}
\]
for its exact mean. Then with probability \(1-o(1)\), **simultaneously for all** \(p\ge b_0/n\),
\[
 \operatorname{Tor} H_{d-1}(Y_d(n,p);\mathbb Z)
           \ \cong\ (\mathbb Z/2)^{P_n(p)} .                    \tag{1}
\]
Consequently at any deterministic \(p_n\ge b_0/n\) the actual torsion law is at total variation distance \(o(1)\) from the law of \((\mathbb Z/2)^{\operatorname{Pois}(\lambda_n(p_n))}\), using the [protected-count bound](linial-meshulam-protected-pentagon-poisson-tv.md). If \(\lambda_n(p_n)\to\infty\), the actual two-rank centered at \(\lambda_n(p_n)\) and divided by \(\sqrt{\lambda_n(p_n)}\) converges to the standard normal law. Here actual two-rank means \(\dim_{\mathbb F_2}(\operatorname{Tor} H_{d-1}/2\operatorname{Tor} H_{d-1})\), also defined off the event (1). In particular at \(p_n=b_0/n\) the exact mean grows as a positive constant times \(n^{5\varepsilon}(\log n)^5\). No process CLT or claim below \(b_0/n\) is asserted.

## 1. The earlier uniform detector gate

Set \(\rho=a-\varepsilon\) and cover scaled densities from \(b_0\) to \(n\) by \(O(\log n)\) deterministic cells \([b,C]\), \(C\le1.01b\), truncated at \(n\). Use the minimal-support characters, their rational full-rank basis, the cone forbidden bound, and the two-mark enumeration of §§1–2 of the terminal theorem. The bound for any size \(s\) detector somewhere in one cell is
\[
 O_d(n^{d-2}(s+d)^5)\,[K_d C e^{-b/(d+1)}]^s .
\]
Uniformly over the cells, the bracket is at most \(n^{-\rho/(d+1)+o(1)}\), since \(b e^{-b/(d+1)}\) is decreasing after the starting point for large \(n\). Fix a deterministic constant \(s_0\) large enough that \(s_0\rho/(d+1)>d-2+2\). The sum for \(s\ge s_0\) over all cells is \(o(1)\). This certificate argument includes every torsion element, prime and mod-four test, not just a fixed observed detector.

For bounded \(s\), use the actual present coface family \(F\) of size \(f\) and the \(v\) labels of the support. All but \(O_d(1)\) among \(ns\) potential cofaces touch exactly one supported row and must be absent. For each abstract type the endpoint expectation bound is \(O_d(n^{v-f}C^f e^{-bs+O_d(b/n)})\), largest in order at the first cell since \(b^f e^{-bs}\) decreases there. The terminal proof has \(s\ge5\), \(f\ge s\), and \(s\ge v-d+2\). Thus for \(s\ge6\) the exponent is at most \(d-2-6\rho+o(1)<0\); for \(s=5\) except the leading case \(s=f=5,\ v=d+3\), it is at most \(d-3-5\rho+o(1)<0\). Both inequalities follow from the strict \(\varepsilon\) bound. All those types are absent with high probability throughout the cells. By the leading classification in §3 of the terminal theorem, the actual torsion on this event has no odd part or order-four summands, and is detected by the private mod-two characters of the live pentagons. Hence its two-rank is bounded above by \(P_n(p)\) simultaneously. The same proof as there obtains this dimension comparison by minimizing a detector of an element annihilated by all site characters, if such an element exists.

## 2. Validation by independent layers, even for later births

Fix a specified site \(i\) and say it is relevant if it is protected at some scaled time \(b\ge b_0\). Relevance is determined entirely by its five private-row stars. Outside them the top clocks therefore remain independent uniforms after conditioning on relevance. As in §4 of the terminal theorem, choose deterministic fresh vertices for this site and write \(\partial C_i=2z_i+w_i\), with \(z_i\) an integral cycle detected by its own private character and \(w_i\) an integral public cycle. The chosen coning of \(w_i\) uses only \(O_d(1)\) top faces \(\tau\) that contain no private row. For each \(\tau\), delete from each private row one label outside \(\tau\), using at most five deletions in total. The resulting vertex set has \(m\ge n-5\) labels, retains \(\tau\), and contains no private row. On it the conditional complex at \(b_0/n\) is ordinary iid.

For a fixed constant \(c_0>c_d\), [Linial–Peled, Theorem 1.4](https://arxiv.org/abs/1410.1281) and vertex exchangeability give the following for the closure of the boundary span (including already sampled faces): the probability a specified \(\tau\) is not in this rational shadow at density \(c_0/m\) tends as \(m\to\infty\) to \(1-(1-t_{c_0})^{d+1}\), where \(t_{c_0}\) is the smallest fixed point of \(e^{-c_0(1-t)^d}\). In particular choose \(c_0\) sufficiently large once so that for all large \(m\) that failure probability is at most \(e^{-c_0/2}\). For example \(e^{-.9c_0}\) is a supersolution for the smaller root at large \(c_0\), so the asymptotic failure is at most \((d+1)e^{-.9c_0}\); this leaves strict slack before the finite-\(m\) bound.

Let \(L=\lfloor b_0/c_0\rfloor-1\). On the induced \(m\)-vertex background, the complex at \(b_0/n\) stochastically contains the union of \(L\) independent iid layers each at density \(c_0/m\). The union probability is at most \(Lc_0/m\le b_0/n\) for large \(n\), since \(m\ge n-5\) and \(b_0=O(\log n)\). Having a rational filling is increasing and only one layer needs to fill the fixed boundary. Its failure in the entire background therefore has conditional probability at most
\[
     (e^{-c_0/2})^L\le e^{c_0} e^{-b_0/2}.
\]
A finite union over \(\tau\) shows, conditionally on site relevance, a failure probability of \(O_d(e^{-b_0/2})\) for validating its public \(w_i\) **by the starting time**, even if its required faces have not yet appeared. Each subsequent actual protection state supplies \(C_i\), so \(2z_i\) is then rationally filled in the actual background and \(z_i\) is an integral torsion class, detected by its site character.

Let \(\mu_0=\lambda_n(b_0/n)=\Theta_d(n^{5\varepsilon}(\log n)^5)\), with constants also depending on \(\varepsilon\). The expected number of relevant sites is \(\mu_0+O_d(\mu_0/b_0)\). Indeed write \(E=5(n-d)-10\) and count sites protected at the starting time plus sites first born later. Per site the later birth probability is exactly
\[
      \int_{b_0}^{n} \frac{5t^4}{n^5}(1-t/n)^E\,dt ,
\]
using independence of the maximum required mark and the prohibited marks. The ratio \((1-t/n)^E/(1-b_0/n)^E\) is at most \(e^{-4(t-b_0)}\) for \(n\) sufficiently large, by differentiating its logarithm. The integral divided by the probability of protection at \(b_0\) is therefore \(O_d(1/b_0)\). Thus the expected number of relevant but invalid sites is \(O_d(\mu_0e^{-b_0/2})=o(1)\), because \(5\varepsilon-\rho/2<0\). This estimate does not need a simultaneous independent coupling across different cone faces or across sites; it is a conditional bound for a single prescribed face, followed by expectation and a union bound.

## 3. No simultaneous overlaps, and evaluation independence

For a fixed cell from §1, count distinct sites protected at any **common** parameter in that cell. Pairings with a conflict between a required mark of either and a prohibition of the other are impossible whenever the two are simultaneously live. For a compatible pair, impose its combined requirements by \(C/n\) and its combined prohibitions absent at \(b/n\), with independent probabilities on distinct faces. The single-site endpoint product is bounded by \(1.01^5\) times the protection probability at \(b/n\). The latter is decreasing at these densities, hence is bounded by the initial probability.

If the pair shares between \(1\) and \(d-2\) old labels, the determining top-face sets are disjoint and the label-pair count is an \(O_d(1/n)\) fraction of all ordered pairs. Their expected number in the cell is \(O_d(\mu_0^2/n)\). If at least \(d-1\) labels are shared, use the same compatible overlap calculation as in the protected-count theorem: given the first site's endpoint requirements, the second has extra endpoint probability at most
\[
       (C/n)^{5-t}(1-b/n)^{(5-r)n-O_d(1)}
             =O_d(n^{-(5-t)}),
\]
where \(t\) and \(r\) count shared required faces and shared private rows. Here \(C\le1.01b\), \(r\le4\), \(t\le4\). The finitely many overlap types with \(k\) shared labels have at most \(O_d(n^{d+3-k})\) choices for the second site and \(k\ge d-1+t\); hence these pairs contribute \(O_d(\mu_0/n)\) per cell. Over the \(O(\log n)\) cells, both overlap bounds tend to zero because \(10\varepsilon<1\). Thus with high probability at each time in the whole range the live sites have disjoint old label sets, even though non-simultaneous sites need not be disjoint.

Whenever all relevant sites were validated by the starting time and the live old label sets are disjoint, their \(z_i\) and private characters pair by the identity over \(\mathbb F_2\). Indeed rows in \(z_i\) are private old rows of its site or rows with \(d-1\) of its own old labels and one fresh vertex. None can be another live site's private row. The validated site classes are therefore independent, giving the lower bound \(P_n(p)\) for the actual two-rank. Combine this with the uniform detector upper bound and the primary/exponent exclusions to obtain (1). The total variation and scalar CLT consequences follow immediately, using the exact finite mean. \(\square\)

**Scope.** The new input relative to the bounded-mean terminal theorem is independent fixed-density validation amplification, permitting a polynomially growing population of genuine carriers in an explicit earlier range. These estimates do not show that the pentagon count governs actual torsion throughout all growing-mean regimes. No statement about the true onset window or a time-indexed Gaussian law is made.