# The square-root logarithmic surprise bound for bounded-degree graphs

Research draft, 17 December 2026. Independent proof check passed; external review pending.

**Theorem.** Let \(X\) be simple random walk on a finite connected simple graph of maximum degree \(D\ge1\), with stationary probability \(\pi\). For distinct vertices \(x,y\) and integers \(t\ge1\),
\[
 \mathbb P_x(\tau_y=t)\ \le\
 \frac{C\sqrt D}{t}\sqrt{1+\log\frac1{\pi(x)}}.
 \tag{1}
\]
In particular with \(n\) vertices and fixed \(D\), the right side is \(O_D(\sqrt{1+\log n}/t)\). This answers the bounded-degree question expressly left open in [Chiclana, *Nonconcentration of hitting times for random walks on graphs*, arXiv:2605.17513, Remark 7.2, p. 13](https://arxiv.org/pdf/2605.17513#page=13). For bounded-degree simple graphs the logarithmic exponent \(1/2\) already has matching-order examples in [Norris–Peres–Zhai, Claim 2.2 and Remark 2.4](https://arxiv.org/pdf/1408.0822#page=7).

A more general intermediate bound holds for discrete-time reversible killed chains with diagonal at least \(\delta>0\): the factor \(\sqrt D\) in (1) is replaced by \(C/\sqrt\delta\). The rate-one continuous-time reversible killed process has an absolute constant in its density bound without a laziness assumption.

## 1. Continuous time from the symmetric analytic sector

Let \(K\) be any nonnegative substochastic kernel on a finite set \(E\), reversible for a positive reference measure \(\mu\) of total mass at most 1. The measure need not be a stationary probability for \(K\); away from killing we only use detailed balance, and write all \(\ell^p\) norms with weights \(\mu\). Put \(A=I-K\). The rate-one Poissonized killed chain has survival probability \(e^{-sA}{\bf1}\) and finite-time killing density \(A e^{-sA}{\bf1}\). This follows by expanding \(e^{-sA}=e^{-s}\sum_{j\ge0}s^jK^j/j!\); no almost sure killing assumption is needed.

For \(p\ge2\), its complex-time extension is contractive on \(\ell^p(\mu)\) for \(|\arg s|\le\theta_p\), where
\(\cot\theta_p=(p-2)/(2\sqrt{p-1})\). This is the classical symmetric sub-Markovian analytic sector of [Liskevich–Perelmuter, Corollary 3.2](https://doi.org/10.1090/S0002-9939-1995-1224619-1); we include the finite proof for the needed constant. For \(\phi(z)=z|z|^{p-2}\), detailed balance writes
\[
 \sum_x\mu(x)(Af)(x)\overline{\phi(f(x))}
 =\sum_x\mu(x)(1-K{\bf1}(x))|f(x)|^p+
 \frac12\sum_{x,z}\mu(x)K(x,z)(f(x)-f(z))
                  \overline{\phi(f(x))-\phi(f(z))}.
 \tag{2}
\]
For a single pair with difference \(v\), integrate \(v\,\overline{D\phi(w)v}\) on the straight connecting segment. At a nonzero \(w\), write \(v=u+i v'\) in radial and tangential coordinates. Apart from the nonnegative factor \(|w|^{p-2}\), the real part is \((p-1)u^2+(v')^2\) and the imaginary part is \((p-2)uv'\). At \(w=0\) the same bound holds by continuity. Therefore the absolute imaginary part of every summand in (2) is at most \(\cot\theta_p\) times its nonnegative real part; the killing term is real nonnegative. Multiplying (2) by \(e^{i\alpha}\) with \(|\alpha|\le\theta_p\) keeps its real part nonnegative. Differentiating the \(p\)-th power of the norm along \(e^{-r e^{i\alpha}A}f\), \(r\ge0\), proves contractivity.

Cauchy's estimate in the disk of radius \(s\sin\theta_p/2\) centered at real \(s>0\), which lies in the sector, gives
\[
 \|A e^{-sA}\|_{p\to p}\le\frac{2}{s\sin\theta_p}
      =\frac{p}{s\sqrt{p-1}}\le\frac{\sqrt{2p}}s .
\]
Since \(\|{\bf1}\|_p\le1\), evaluation at \(x\) costs at most \(\mu(x)^{-1/p}\). Choose \(p=\max(2,\log(1/\mu(x)))\), for which \(\mu(x)^{-1/p}\le e\). The continuous-time density is therefore at most
\[
 \frac{C}{s}\sqrt{1+\log(1/\mu(x))}.
 \tag{3}
\]

## 2. An exact pointwise de-Poissonization under uniform laziness

Suppose now \(K(x,x)\ge\delta\) on \(E\), for \(0<\delta<1\), and write \(K=\delta I+(1-\delta)\widehat K\), with \(\widehat K\) substochastic. Let \(J\in\{1,2,\ldots,\infty\}\) be the number of \(\widehat K\)-steps to kill the walk. Conditional on \(J=m<\infty\), the discrete killing time for \(K\) is a sum of \(m\) independent geometric variables with success probability \(1-\delta\) on \(\{1,2,\ldots\}\). The rate-one Poissonized \(K\)-time is conditionally gamma of shape \(m\) and rate \(1-\delta\), by independent thinning of its attempted jumps. \(J=\infty\) contributes zero to either finite-time law.

For integers \(1\le m\le t\), the ratio of the discrete mass at \(t\) to the continuous density at the *same* \(t\), conditional on \(m\), is exactly
\[
 \frac{\binom{t-1}{m-1}(1-\delta)^m\delta^{t-m}}
 {(1-\delta)^m t^{m-1}e^{-(1-\delta)t}/(m-1)!}
 =\frac{\mathbb P\{\operatorname{Pois}(\delta t)=t-m\}}
        {\mathbb P\{\operatorname{Pois}(t)=t-1\}} .
 \tag{4}
\]
For \(m>t\) the numerator before division is zero. The denominator on the right is the mode mass \(\mathbb P(\operatorname{Pois}(t)=t)\ge c/\sqrt t\) for all integer \(t\ge1\). A Poisson variable of mean \(\lambda\) has maximum mass at most \(C/\sqrt{1+\lambda}\) by Stirling at \(\lfloor\lambda\rfloor\) for \(\lambda\ge1\), and the bound 1 for \(\lambda<1\). Thus (4) is at most \(C\sqrt{t/(1+\delta t)}\le C/\sqrt\delta\), including \(m=t=1\). Averaging over \(m\) and applying (3) proves the claimed discrete bound with \(1/\sqrt\delta\).

## 3. Killing before squaring gives the bounded-degree result

For simple random walk kill on first hitting \(y\), and let \(Q\) be the restriction of the transition kernel to \(E=V(G)\setminus\{y\}\). For \(x\in E\), its survival after \(j\) steps is \(Q^j{\bf1}(x)=\mathbb P_x(\tau_y>j)\). Define the integer block killing time \(M=\lceil\tau_y/2\rceil\), with \(M=\infty\) if \(\tau_y=\infty\). It starts no earlier than block 1, even if \(\tau_y=1\). Its survival after block \(r\) is exactly \((Q^2)^r{\bf1}(x)\). In particular \(\mathbb P_x(\tau_y=t)\le\mathbb P_x(M=\lceil t/2\rceil)\). One must square the killed kernel \(Q\), not kill the squared original transition, since a visit to \(y\) in the middle of a pair kills the block.

A vertex outside \(y\) with sole neighbor \(y\) has an isolated zero row and column of \(Q\). When starting there \(\tau_y=1\) deterministically (so (1) is immediate); otherwise these vertices may be removed without effect. The kernel \(Q^2\) on the remaining vertices is substochastic and reversible for the restricted original stationary measure \(\pi\), whose total mass is at most 1. At every remaining \(u\),
\[
 (Q^2)(u,u)
   =\sum_{\substack{v\sim u\\v\ne y}}
                 \frac{1}{\deg u\,\deg v}
   \ \ge\ \frac{\deg u-{\bf1}_{\{u\sim y\}}}{D\deg u}
   \ \ge\ \frac1{2D}.
\]
In the last inequality, if \(u\sim y\) and \(u\) remains then \(\deg u\ge2\); otherwise all neighbors are counted. Apply §2 with \(\delta=1/(2D)\) and \(\lceil t/2\rceil\ge t/2\). This proves (1).

## Exact priority

Norris–Peres–Zhai's originally printed square-root logarithmic question concerns all finite reversible chains. Chiclana's May 2026 Remark 7.2 disproves it for unbounded-degree simple graphs and explicitly leaves bounded-degree simple graphs open. That published counterexample and Chiclana's separate disproof of Holroyd's interval conjecture are prior; neither is claimed here. The analytic sector itself is also classical. The key point here is the atom-to-density comparison (4), then squaring only *after* killing and using the resulting uniform diagonal bound for simple bounded-degree walks.