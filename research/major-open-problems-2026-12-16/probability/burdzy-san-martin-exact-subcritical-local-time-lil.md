# Exact local-time LIL on every fixed subcritical iterated-logarithm curve

Let \(B\) be standard real Brownian motion, fix \(0<a<1\), and let \(\theta_a\) be any deterministic smooth function equal, for all large \(t\), to \(a\sqrt{2t\log\log t}\). In the standard occupation-density local-time normalization,
\[
 \boxed{\displaystyle
 \limsup_{t\to\infty}\frac{L_t^0(B-\theta_a)}
                         {\sqrt{2t\log\log t}}
 = C(a):=\max_{0<r<1}
        \sqrt{(1-r)\bigl(1-a^2+(a^2/4)\log r\bigr)_+}
 }\qquad\text{a.s.}
 \tag{1}
\]
Equivalently, let \(y>1\) solve \(y-1+\log y=4(1-a^2)/a^2\); then \(C(a)=a(y-1)/(2\sqrt y)\). It is strictly decreasing on \(0<a<1\), has limit 1 as \(a\downarrow0\), and is asymptotic to \(2(1-a)\) as \(a\uparrow1\).

**Scope.** [Burdzy–San Martín, *Iterated law of iterated logarithm* (1995), Theorem 1(i), author PDF p. 2](https://digital.lib.washington.edu/bitstreams/f3956a36-0d86-40e8-95a4-f389df417323/download#page=2) gives the near-critical expansion \(2\varepsilon+o(\varepsilon)\) for \(a=1-\varepsilon\), not the explicit coefficient for fixed subcritical \(a\). Their Theorem 1(ii) already gives a different, finer normalization at \(a=1\); we do not improve that. Their separate stated Problem (i) is finite-time **stochastic** ordering, not (1)'s limsup ordering. This note gives a sharp form of their leading subcritical theorem, not an answer to that finite-time problem. The short-window action below comes directly from Schilder's theorem, Tanaka reflection and a Cameron–Martin change of measure. A targeted search for a fixed-subcritical exact constant did not locate a primary overlap.

## 1. The finite-window action

Fix \(0<\delta<1\). Let \(v\to\infty\), \(f_v\to f\) in \(C^2[\delta,1]\), and consider a process \(X\) on \([\delta,1]\) whose initial law is \(N(v(z_v-f_v(\delta)),\delta_v)\) with \(\delta_v\to\delta\), \(0<\delta_v\le\delta\), \(z_v\to0\), and whose subsequent increments are independent Brownian increments with drift \(-v f_v'(s)\,ds\). Write \(x=X/v\) and \(l=L^0_{[\delta,\cdot]}(X)/v\), with accumulated local time set to zero at \(\delta\). The upper large-deviation bound on all closed path sets has speed \(v^2/2\) and rate
\[
 I_f(x,l)=\frac{(x(\delta)+f(\delta))^2}{\delta}
          +\int_\delta^1\bigl[(x'(s)+f'(s))^2+l'(s)^2\bigr]\,ds.
 \tag{2}
\]
It is infinite outside absolutely continuous \(x,l\) with \(l_\delta=0\), \(l\) nondecreasing, and \(dl\) supported on \(\{x=0\}\). We will also use the lower bound on a neighborhood of a finite-rate shape where \(x(\delta)<0\), \(x<0\) until some \(r>\delta\), and \(x=0\) from \(r\) to 1. The bounds hold uniformly as \(|z_v|\le o(1)\) and \(\delta_v\to\delta\) at a prescribed deterministic rate; this only means that the estimates below have the same limiting constants along every such sequence.

To prove this, use first the reference law with initial \(N(0,\delta)\) and zero drift. Tanaka's formula says \((|X|,L^0)\) is the Skorokhod reflection and regulator of \(|X_\delta|+W\), where \(W\) is standard Brownian motion in the shifted interval and independent of \(X_\delta\). In fact the martingale \(\int_\delta^s\operatorname{sgn}(X_u)dX_u\) has deterministic bracket \(s-\delta\) and is Brownian relative to the filtration that includes \(X_\delta\); the zero set has zero Lebesgue time. Schilder's theorem and the half-normal initial law give rate \(m(\delta)^2/\delta+\int_\delta^1(m')^2\) for the scaled reflecting input \(m\), which must start nonnegative. Reflection and its regulator are continuous in the uniform norm, and the inverse on their joint image is \(m=r-l\) for reflected coordinate \(r\). Its finite-rate regulator is absolutely continuous (the increment of the running minimum on an interval is bounded by the variation of the input there). Its derivative is supported on \(r=0\); \(r'\) vanishes almost everywhere on that set. Thus the reflected-pair rate is \(r(\delta)^2/\delta+\int(r'^2+l'^2)\) with the indicated support condition.

For the upper bound, the image of any closed signed-pair path set under \((x,l)\mapsto(|x|,l)\) is closed: if \((|x_j|,l_j)\) converges uniformly then the signed \(x_j\)'s are bounded and equicontinuous. Indeed if two times have opposite signs an intermediate zero bounds their difference by twice the modulus of \(|x_j|\); the same-sign case is immediate. Extract a uniformly convergent subsequence of \(x_j\). Any continuous sign lift of an absolutely continuous \(r\ge0\) is itself absolutely continuous with \(x'^2=r'^2\) almost everywhere: the variation inequality on each interval follows by inserting an intermediate zero if signs differ. This proves the upper bound for \((x,l)\) under the reference law. For the required lower bound, a small tube around \((|x|,l)\), and initial sign negative, force the signed path into any prescribed tube around \((x,l)\). The sign cannot change on \([\delta,r-\eta]\) if the reflected tube is sufficiently small, and \(|x|\) is uniformly small on \([r-\eta,1]\) for \(\eta\) small. Choosing the initial sign costs exactly \(1/2\) independently of the reflected input. The reflected-pair lower bound therefore gives the required signed lower bound.

Finally change from the reference law using the initial normal density ratio and the Cameron–Martin formula. The log of the density, divided by \(v^2/2\), is
\[
 \frac{\log(\delta/\delta_v)}{v^2}
 +\frac{x(\delta)^2}{\delta}
 -\frac{(x(\delta)+f_v(\delta)-z_v)^2}{\delta_v}
 -2\int_\delta^1f_v'\,dx-\int_\delta^1(f_v')^2\,ds .
 \tag{3}
\]
The integral against \(x\) is interpreted by integration by parts, hence is continuous in the uniform path norm. Formula (3) converges uniformly on bounded signed-path sets to the corresponding expression with \(f,z=0,\delta_v=\delta\). For the upper bound the expression is bounded above by \(O(1+\|x\|_\infty)\) uniformly for large \(v\); use \(\delta_v\le\delta\) for the quadratic initial term. Under the reference law the Gaussian bound \(P(\|x\|_\infty>R)\le C e^{-c v^2 R^2}\) makes the contribution of unbounded signed-path sets exponentially negligible as \(R\to\infty\), even under the density weight. On bounded sets one may divide the continuous limiting density exponent into finitely many closed strips and use the reference upper bound, then send the strip width to zero. The lower bound applies on a small open neighborhood of the chosen shape by the same uniform density convergence. Subtracting the limiting log-density from the reference rate yields exactly (2).

## 2. Optimizing contact time for \(f(s)=a\sqrt s\)

For \(b>0\), put
\[
 J_a(b)=\min_{0<r<1}\left\{a^2+\frac{a^2}{4}\log(1/r)+\frac{b^2}{1-r}\right\}.
 \tag{4}
\]
For every finite-rate path with \(l(1)\ge b\), write \(y=x+f\), extending \(y\) linearly from 0 to \(y(\delta)\) on \([0,\delta]\). The contact set \(S=\{s\in[\delta,1]:y(s)=a\sqrt s\}\) has positive Lebesgue measure \(d\), since \(l'\) is supported there and \(l(1)\ge b\). By Cauchy–Schwarz, the energy up to its first contact \(u\) is at least \(y(u)^2/u=a^2\). On the contact set, \(y'=a/(2\sqrt s)\) almost everywhere (the derivative of an absolutely continuous function vanishes almost everywhere on any one of its level sets). Since \(1/s\) decreases, the energy there is at least \((a^2/4)\int_{1-d}^1 ds/s\). These two energies are disjoint except at the first instant. The local-time energy is at least \(b^2/d\). Together these prove \(I_f\ge J_a(b)\) even when the finite window is restricted away from zero.

Conversely, pick any \(\delta<r<1\). Take \(y(s)=a s/\sqrt r\) before \(r\), and \(y(s)=a\sqrt s\) thereafter. Take \(l(s)=0\) before \(r\) and linear from 0 to \(b'\) on \([r,1]\). This \(x=y-f\) is strictly negative on \([\delta,r)\), so the signed lower bound applies with cost exactly the expression in (4) at \(r,b'\). Choosing \(b'>b\) arbitrarily close to \(b\) gives the desired lower probabilities whenever this cost is below a prescribed rate. The cost \(J_a(b)\) is continuous and strictly increasing in positive \(b\): minimizers stay in a compact subinterval for \(b\) in any compact positive interval, and each expression increases at least by the increase in \(b^2\). Its right limit at zero is \(a^2<1\) and it tends to infinity. Therefore there is just one threshold where \(J_a(b)=1\), namely \(C(a)\) of (1).

## 3. From window deviations to the almost-sure limsup

Write \(v_t=\sqrt{2\log\log t}\) and \(A_t=L_t^0(B-\theta_a)\). After scaling physical time by \(t\) and space by \(\sqrt t\) on \([\delta,1]\), the curve is \(v_tf_t\), where \(f_t(s)=a\sqrt{s}\sqrt{\log\log(ts)/\log\log t}\to a\sqrt s\) in \(C^2\) on that fixed interval (the first two derivatives of the logarithm ratio tend uniformly to zero there). The physical window's local-time increment divided by \(\sqrt t\,v_t\) is exactly \(l(1)\) in §1. Thus for any \(b>C(a)\) and a geometric grid \(t_j=q^j\), \(q>1\), the upper window probabilities are summable: they are at most \(j^{-J_a(b)+o(1)}\).

The full limsup \(M=\limsup A_t/(\sqrt t\,v_t)\) is finite: Tanaka bounds \(A_t\) by the absolute values of \(B_t-\theta_a(t)\) and its sign stochastic martingale plus the total variation of \(\theta_a\) and fixed initial constants. The martingale is Brownian by its deterministic bracket; the ordinary LIL and eventual monotonicity of \(\theta_a\) give finiteness. The discarded initial contribution \(A_{\delta t}/(\sqrt t\,v_t)\) has limsup at most \(\sqrt\delta\, M\). Monotonicity of \(A_t\) between grid points loses at most \(\sqrt q\), giving \(M\le\sqrt q\,(b+\sqrt\delta\,M)\). Send \(\delta\downarrow0,\ q\downarrow1,\ b\downarrow C(a)\) along countable choices.

For \(0<b<C(a)\), choose \(r,b'>b\) with the cost \(E\) in (4) at \(r,b'\) strictly below 1, and fix \(\delta<r\). Take \(t_j=\exp(j^\zeta)\) with \(1<\zeta<1/E\), and let \(u_t=t_{j-1}\) at \(t=t_j\). The observation window starts after \(u_t\) for all sufficiently large \(j\). Conditional on the Brownian past at \(u_t\), the variance of the reference-scaled Brownian coordinate at \(\delta\) is \(\delta_v=\delta-u_t/t\), and the unshifted initial mean divided by \(v_t\) is \(z_v=B_{u_t}/(\sqrt t\,v_t)\). By the ordinary LIL, \(|z_v|\le j^{-1}\) eventually almost surely, since \(u_t/t\) decays faster than any inverse power of \(j\). The lower bound in §1 is uniform under this deterministic bound and gives conditional probabilities at least \(j^{-\zeta(E+o(1))}\) of realizing a tube with window normalized local time \(>b\). Conditional Borel–Cantelli now gives infinitely many, and \(A_t\) is at least its window increment. Countably increasing \(b\) proves (1).

Finally for fixed \(a\in(0,1)\) the positive maximum in (1) is at an interior \(r\). Differentiating the squared objective gives \(1/r-1+\log(1/r)=4(1-a^2)/a^2\) at the optimum and the stated formula for \(C(a)\). Strict decrease follows since the squared objective decreases strictly with \(a\) at every such \(r\). Its limit as \(a\downarrow0\) is 1, by fixing arbitrarily small \(r>0\). Expansion at \(a\uparrow1\) in the implicit equation gives \(y-1\sim 2(1-a^2)/a^2\), hence \(C(a)\sim 2(1-a)\).
