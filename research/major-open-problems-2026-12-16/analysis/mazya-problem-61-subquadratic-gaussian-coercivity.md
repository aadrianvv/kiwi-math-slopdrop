# Maz'ya Problem 61 below \(p=2\): two Gaussian foci in a compactly supported test

[Maz'ya, Problem 61, §7.7, p. 31 (2018)](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=31) asks whether [Hörmander's bounded-domain \(L^2\) estimate](https://doi.org/10.1007/BF02392492) \(\|u\|_2\le C\|P(D)u\|_2\), for arbitrary nonzero constant-coefficient differential operators and \(u\in C_c^\infty(\Omega)\), extends with \(L^p\) on both sides.

**Theorem.** For every \(1\le p<2\) the bounded-domain estimate fails for a real constant-coefficient differential operator. In fact
\[
 P_2=\partial_t^2+\Delta_x^2,\qquad x\in\mathbb R^{2k},
\]
fails in every nonempty open set once \(k(1/p-1/2)+1/p>4\); the test functions can be real. The complex operator \(P_1=i\partial_t+\Delta_x\) already fails when \(k(1/p-1/2)+1/p>2\). A single-focus version gives failure for the same operator family above \(2\), as recorded in §3; the separate wave counterexample already establishes the above-\(2\) universal failure. Thus in the unrestricted dimension-and-operator formulation \(2\) is the only universal exponent. The stated sufficient dimension bounds are not asserted sharp.

**Prior and distinction.** The failure of fixed-time \(L^p\) Schrödinger propagation is classical, in the setting of [Hörmander's translation-invariant-operator estimates (1960)](https://doi.org/10.1007/BF02547187). It does not imply a lower bound failure for the compactly supported space–time tests in Problem 61: in particular it does not arrange small forcing on **both** ends of the time support. Our two-focus construction below does that directly. The [separate radial wave construction](mazya-problem-61-wave-coercivity-counterexample.md) provides the \(p>2\) part using another operator and explicitly does not treat \(p<2\). Targeted searches by original problem number, same-exponent local coercivity, and compactly supported Schrödinger tests did not locate an exact subquadratic antecedent.

## 1. The Gaussian and the real operator

For \(y\in\mathbb R^k\), put \(Z(s)=1+2is/\epsilon^2\) and
\[
 w_\epsilon(s,y)=\pi^{-k/4}\epsilon^{-k/2}Z(s)^{-k/2}
          \exp\!\left(-\frac{|y|^2}{2\epsilon^2 Z(s)}\right),\qquad
 \sigma(s)=\epsilon|Z(s)|.
\]
The power uses the analytic branch on \(\operatorname{Re} Z>0\). Direct differentiation gives \((i\partial_s+\Delta_y)w_\epsilon=0\), and
\[
 |w_\epsilon(s,y)|=\pi^{-k/4}\sigma(s)^{-k/2}
 e^{-|y|^2/(2\sigma(s)^2)},\qquad
 \|w_\epsilon(s)\|_p=C_{k,p}\sigma(s)^{k(1/p-1/2)}.
 \tag{1}
\]
For every fixed derivative order \(|\gamma|\) the spatial derivative has \(L^p\)-norm at most \(C_{\gamma,k,p}\epsilon^{-|\gamma|}\|w_\epsilon(s)\|_p\), uniformly in \(s\): in the variable \(y/\sigma(s)\), coefficients from differentiating the exponential are bounded by powers of \(\sigma/|\epsilon^2Z|=\epsilon^{-1}\) and \(|\epsilon^2 Z|^{-1}\le\epsilon^{-2}\). The resulting polynomial times Gaussian also yields a Gaussian tail estimate for each such derivative. In particular the time derivative has norm at most \(C\epsilon^{-2}\|w_\epsilon(s)\|_p\) by the equation.

A product of these waves in disjoint spatial coordinates, using the same time with independent shifts of \(s\), solves \(P_1v=0\). It also solves \(P_2v=0\) because \(\partial_t v=i\Delta_xv\). Its spatial derivative and tail bounds follow by the product formulas and (1), and \(\|\partial_t v(t)\|_p\le C\epsilon^{-2}\|v(t)\|_p\).

## 2. Cut the two ends at different foci

Choose \(0<\alpha<1\), set \(T_\epsilon=\epsilon^{1+\alpha}\), and on \(x=(y,z)\in\mathbb R^k\times\mathbb R^k\) take
\[
 v(t,y,z)=w_\epsilon(t+T_\epsilon,y)\,w_\epsilon(t-T_\epsilon,z).
\]
Let \(\chi_\epsilon(t)\in[0,1]\) be smooth, equal to one on \(|t|\le T_\epsilon-\epsilon^2\), zero on \(|t|\ge T_\epsilon+\epsilon^2\), with its two transitions each of length \(2\epsilon^2\) and derivative bounds \(C_j\epsilon^{-2j}\) for orders \(j=1,2\). Such functions are products of two shifted smooth step cutoffs. Let \(\eta\) be a fixed smooth spatial cutoff, equal to one on the unit ball and zero outside the ball of radius two, and take \(u_\epsilon=\eta\chi_\epsilon v\). All tests are smooth and supported in the same compact cylinder. Put \(b=1/p-1/2>0\).

On \(|t|\le T_\epsilon/2\) both widths are comparable to \(T_\epsilon/\epsilon=\epsilon^\alpha\), and the fixed spatial cutoff retains a uniformly positive fraction of the Gaussian \(L^p\) mass. On either transition, one width is comparable to \(\epsilon\) and the other to \(\epsilon^\alpha\). Thus (1) gives
\[
 \|u_\epsilon\|_p\gtrsim\epsilon^{(1+\alpha)/p+2\alpha kb},\qquad
 \|\eta[\partial_t^2,\chi_\epsilon]v\|_p
 \lesssim\epsilon^{-4+2/p+(1+\alpha)kb}.
 \tag{2}
\]
For the second bound expand the commutator as \(\chi_\epsilon''v+2\chi_\epsilon'\partial_t v\), use the time derivative bound, and integrate over transition lengths \(O(\epsilon^2)\). For \(P_1\) the analogous commutator is \(i\chi_\epsilon'v\), changing \(-4\) to \(-2\) in (2). The entire other commutator for \(P_2\) is \(\chi_\epsilon[\Delta_x^2,\eta]v\); its coefficients are bounded, supported in \(1\le |x|\le2\), and multiply derivatives of order at most three. Throughout the time support the two widths are at most \(C\epsilon^\alpha\), so the derivative tail bound from §1 makes this commutator \(O(\epsilon^{-M}\exp(-c\epsilon^{-2\alpha}))\) for some fixed \(M,c>0\). The same applies to the lower-order \(P_1\) spatial commutator. Since \(P_jv=0\), these are all the errors.

For \(P_2\), the ratio \(\|u_\epsilon\|_p/\|P_2u_\epsilon\|_p\) is bounded below by a positive constant times
\[
 \epsilon^{4-(1-\alpha)(kb+1/p)} .
\]
The strict dimension condition lets us choose \(\alpha>0\) sufficiently small that the exponent is negative. The \(P_1\) computation is identical with \(4\) replaced by \(2\). For the real operator, take either the real or the imaginary part of each test, whichever has \(L^p\)-norm at least half the complex norm. Its forcing norm does not increase. A fixed parabolic dilation \((t,x)\mapsto(r^2t,rx)\) and translation place the compact containing cylinder in any given open ball. They change the ratio only by a fixed factor, since \(P_j\) has parabolic order \(2j\).

## 3. The corresponding single-focus calculation for \(p>2\)

For comparison only, take one Gaussian of (1) in \(d\) spatial dimensions, now \(b=1/p-1/2<0\), focused at \(t=0\). Take the same \(\eta\) and a smooth time cutoff equal to one on \(|t|\le T_\epsilon/2\) supported on \(|t|\le T_\epsilon\), with derivatives \(O(T_\epsilon^{-j})\). The numerator has lower bound \(\epsilon^{2/p+db}\) by restricting to \(|t|\le\epsilon^2\). On the time-commutator support the width is comparable to \(\epsilon^\alpha\). The two \(P_2\) time terms are bounded by \(C\epsilon^{-3-\alpha+(1+\alpha)/p+\alpha db}\), since \(T_\epsilon^{-2}\le T_\epsilon^{-1}\epsilon^{-2}\). Spatial errors are again super-polynomial. The ratio thus diverges for some small \(\alpha>0\) when \(d(1/2-1/p)>3+1/p\). For \(P_1\) the corresponding condition is \(d(1/2-1/p)>1+1/p\). These bounds also include \(p=\infty\) with \(1/p=0\). The new scope relative to the prior wave argument is the failure for every exponent less than \(2\).
