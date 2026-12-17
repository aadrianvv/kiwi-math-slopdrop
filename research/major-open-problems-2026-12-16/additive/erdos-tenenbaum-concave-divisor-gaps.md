# Continuous full-support limits for concave divisor-gap tolls

Research companion, 17 December 2026. A generalization of the [dyadic-divisor continuity theorem](erdos-tenenbaum-dyadic-divisor-continuity.md), with independent proof audit. The qualitative existence of limiting distributions for the bounded tolls was already proved by Erdős and Tenenbaum.

Let \(\rho\) be a probability measure on \((0,\infty)\) and use the notation \(Z_w(n)\) of the dyadic manuscript. Put \(S_\rho(n)=\int Z_w(n)\,\rho(dw)\). **Theorem.** For every such \(\rho\), \(S_\rho(n)\) under uniform sampling of \(n\le x\) converges in law to an atomless probability distribution with support \([0,1]\).

Equivalently, if \(d_1<\cdots<d_{\tau(n)}\) are the divisors of \(n\), the theorem covers the normalized sum of any nondecreasing concave toll \(g\) on their consecutive log-gaps, with \(g(0+)=0\), \(g(\infty)=1\) (the missing final gap contributes \(1/\tau(n)\)). Indeed \(g(t)=\int\min(1,t/w)\rho(dw)\). For the converse representation, if \(\nu=-dg'_+\), then \(\int\min(w,t)\nu(dw)=g(t)\) by integration of the right derivative and Fubini, and \(\rho(dw)=w\nu(dw)\) has total mass one.

## Exact transfer from integers

Take \(\theta(u)=1-g(-\log u)\) for \(0<u\le1\), with the continuous limit at \(u=0\). The gap formula gives
\[
  1-S_\rho(n)=\frac1{\tau(n)}\sum_{j<\tau(n)}\theta(d_j/d_{j+1}).
\]
In the proof of [Erdős–Tenenbaum, *Sur les diviseurs consécutifs d’un entier*, Proposition 1 and (22), pp. 135–138](https://www.numdam.org/item/10.24033/bsmf.1981.pdf#page=12), this normalized bounded toll is approximated outside an exceptional upper density \(O(\varepsilon)\), with error \(O(\varepsilon)\), by its value on the full smooth part preceding the first of a finite list of prime-free bands. At any fixed \(\varepsilon\) the endpoints are fixed; the first endpoint tends to infinity as \(\varepsilon\downarrow0\), and the no-band case has upper density \(O(\varepsilon)\). The actual smooth-part construction uses intervals \((l_i,l_{i+1}]\) and includes all prime powers with prime at most \(l_i\). Thus the joint finite valuations, including the selected band, converge under ordinary sampling to the independent geometric valuations in the dyadic paper (§1); first truncate valuation heights to apply CRT, then remove the truncation.

In the product model each \(Z_w\) decreases when fresh prime factors are included, so \(S_\rho\) does too and converges by bounded convergence in \(w\) to \(S_\rho^\infty=\int Z_w^\infty\rho(dw)\). On the good-band event the chosen smooth value lies between the value at the first possible endpoint and \(S_\rho^\infty\). The first endpoint tends to infinity; testing against bounded Lipschitz functions and then sending \(\varepsilon\to0\) proves the stated transfer.

## No atoms and full support

On the probability-one event of fixed-shift propinquity (dyadic paper §2), stable under all finite exponent modifications, the comparison of interval widths and positivity at \(\log 2\) give positivity simultaneously at every positive width. For each width \(w\), each prime \(p\), and any finite modifications, find a finite witness overlap at tolerance \(<w/2\) using only primes past \(p\). The propagated overlap of §3 then gives a strict decrease in \(Z_w^\infty\) whenever a zero exponent becomes any positive exponent. The choices of \(w\) need no further probability-one events, since the fixed-shift assertion holds for every tolerance and positivity follows deterministically from the comparison with \(\log 2\). Thus the integral \(S_\rho^\infty\) is strictly decreasing under every such bit change. Its level sets in the active independent fair bits are antichains, exactly as in §3 of the dyadic paper. The number of active bits diverges, and Sperner gives probability zero to every level.

For each fixed integer \(D\), force the valuation prefix through a large cutoff to equal \(D\). At each fixed width \(w\), the tail submultiplicativity and separated-translate comparison from §4 of the dyadic paper imply convergence to \(Z_w(D)\) in the exterior environment. Bounded convergence in that environment and in \(w\) gives convergence to \(S_\rho(D)\); each fixed prefix has positive probability, so \(S_\rho(D)\) lies in the support. To show density of these finite values, append new primes \(p,q\to\infty\) with \(\log(q/p)\to s\ge0\). For any fixed \(w\), the outer copies are eventually disjoint and the two inner copies have limiting overlap \(|U_w(D)\cap(U_w(D)+s)|\). Dominated convergence therefore gives the limiting ratio
\[
 \frac{S_\rho(Dpq)}{S_\rho(D)}
 \longrightarrow
 1-\frac{1}{4S_\rho(D)}
       \int\frac{|U_w(D)\cap(U_w(D)+s)|}{w\tau(D)}\,\rho(dw).
\]
The right side is continuous in \(s\), starts at \(3/4\) and tends to \(1\), by dominated convergence at each step. The PNT gives primes realizing arbitrarily close approximations to each \(s\). Repeated finite multipliers beginning at \(D=1\) give values dense in \([0,1]\), proving full support.

For \(r>0\), choosing \(\rho(dw)=r^2 w e^{-rw}\,dw\) gives \(g(t)=1-e^{-rt}\). Hence \(\tau(n)^{-1}\sum_{j<\tau(n)}(d_j/d_{j+1})^r\) also has an atomless full-support limit. For \(r=1\), [Erdős, 1982, p. 67](https://users.renyi.hu/~p_erdos/1982-33.pdf#page=9) explicitly credits continuity to joint work, while his [1985 survey, p. 63](https://www.renyi.hu/~p_erdos/1985-33.pdf#page=5) reports that they could not prove it. We credit the earlier assertion and present this case as a reproof within the wider family, not a fresh solution to Erdős Problem #673. Neither this note nor the dyadic companion resolves the already settled numbered problem #448, and this note does not prove a stronger smoothness statement such as absolute continuity.
