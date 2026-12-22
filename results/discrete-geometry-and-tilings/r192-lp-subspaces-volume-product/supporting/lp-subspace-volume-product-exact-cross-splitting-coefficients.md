# Exact volume-product coefficients for splitting an Lp cross

**Scope.** This is a quantitative companion to [R192](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r192-lp-subspaces-volume-product/PROOF.md) and [the sharp transport/Banach–Mazur moduli](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/geometry/lp-subspace-volume-product-optimal-moduli.md). The latter already finds the three scales, with matching two-sided estimates but no directional leading coefficients. Here every axis may split according to its own arbitrary bounded centered law, giving an exact leading functional in all dimensions and all three regimes. The proof uses convex conjugation rather than the stable-determinant inequality. This is not a new solution of AIM Problem 12 or an exact coefficient for every possible near-extremizing family. [Campi–Gronchi](https://doi.org/10.1112/S0025579300000036), [Böröczky–Hug](https://www.renyi.hu/~carlos/zonoidstab.pdf) and [Li–Sun](https://www.mdpi.com/2075-1680/15/2/98) are distinct volume, endpoint, or stability results; targeted searches did not locate the local split-cross expansion here.

## 1. Statement

Fix $n\ge2$, $1<p<2$, and $q=p/(p-1)$. For every $i$ let $V_i$ be a bounded centered random vector in $e_i^\perp\subset\mathbb R^n$. Expectations for different $i$ need not use the same probability space. Let $K_\varepsilon$ have norm power
\[
  \|x\|_{K_\varepsilon}^p=\sum_{i=1}^n E|x_i+\varepsilon V_i\cdot x|^p,
\quad
 \Delta_\varepsilon=\frac{|K_\varepsilon|\,|K_\varepsilon^\circ|}{|B_p^n|\,|B_q^n|}-1 .
\]
This is a norm of a real $L_p$ subspace: Minkowski gives the triangle inequality and Jensen bounds its norm power below by $\sum |x_i|^p$. That bound on each nonzero displacement also shows strict convexity of the norm power, because at least one summand sees a nonzero displacement with positive probability. Let $M_r=\int_\mathbb R e^{-|y|^r/r}\,dy$, let $Y_j$ be iid with density $e^{-|y|^q/q}/M_q$, put $\Xi_j=\operatorname{sgn}(Y_j)|Y_j|^{q-1}$, and write $\Xi$ for their vector. All slope laws in these expressions are independent of $\Xi$, and $V_i'$ is an independent copy of $V_i$. Then:
\[
\begin{array}{ll}
1<p<3/2:\!
 &\displaystyle\lim_{\varepsilon\downarrow0}\frac{\Delta_\varepsilon}{\varepsilon^{2p-1}}
  =\frac{\kappa_p}{M_q}\sum_i E| (V_i-V_i')\cdot\Xi|^{2p-1},\\[4pt]
p=3/2:\!
 &\displaystyle\lim_{\varepsilon\downarrow0}\frac{\Delta_\varepsilon}{\varepsilon^2\log(1/\varepsilon)}
  =\frac{(p-1)^2}{M_q}\sum_i E(V_i\cdot\Xi)^2,\\[4pt]
3/2<p<2:\!
 &\displaystyle\lim_{\varepsilon\downarrow0}\frac{\Delta_\varepsilon}{\varepsilon^2}
  =\frac{p-1}{2}(A_{\mathrm d}-A_{\mathrm p})\sum_i E|V_i|^2 .
\end{array}\tag{1}
\]
The constants are
\[
 \kappa_p=\frac14\int_{\mathbb R}
  [j_p(t+1)-j_p(t)]^2\,dt
   =\frac{\Gamma(p)^2\sin^2(\pi p/2)}
      {\Gamma(2p)\sin(\pi(p-1/2))},
 \quad j_r(t)=\operatorname{sgn}(t)|t|^{r-1},
\]
\[
 A_{\mathrm d}=q\,\frac{\Gamma(2-3/p)\Gamma(1+1/p)}
                         {\Gamma(1-1/p)^2},
 \qquad
 A_{\mathrm p}=p\,\frac{\Gamma(1-1/p)\Gamma(3/p)}
                         {\Gamma(1/p)^2}.
\]
Each coefficient in (1) is positive unless all $V_i=0$ a.s., in which case $K_\varepsilon=B_p^n$ exactly.

## 2. Convex conjugation and global bounds

Set $\Phi_\varepsilon=\|\cdot\|_{K_\varepsilon}^p/p$, $G_\varepsilon=\Phi_\varepsilon^*=\|\cdot\|_{K_\varepsilon^\circ}^q/q$, and $R_\varepsilon=\Phi_\varepsilon-\Phi_0$. The volume ratio is the product of the relative integrals of $e^{-\Phi_\varepsilon}$ and $e^{-G_\varepsilon}$, by homogeneity. At $y$, put $x^0=j_q(y)$ coordinatewise, $x^\varepsilon=\nabla G_\varepsilon(y)$ (the unique conjugate optimizer), and $\delta_\varepsilon=G_0-G_\varepsilon$. Then
\[
 0\le \delta_\varepsilon(y)
   =D_{\Phi_0}(x^\varepsilon,x^0)+R_\varepsilon(x^\varepsilon)
   =\Phi_\varepsilon(x^\varepsilon)-y\cdot x^\varepsilon+G_0(y)
   \le R_\varepsilon(x^0).
\tag{2}
\]
Here $D_{\Phi_0}(u,v)=\Phi_0(u)-\Phi_0(v)-\nabla\Phi_0(v)\cdot(u-v)$ is nonnegative. Subtract the canceled linear term in each centered summand. With $x_{\hat i}$ denoting $x$ off coordinate $i$ and a fixed bound on the slope laws, the $i$th remainder satisfies
\[
 0\le R_{\varepsilon,i}(x)\le
 C\min\{\varepsilon^p |x_{\hat i}|^p,\,
          \varepsilon^2 |x_{\hat i}|^2 |x_i|^{p-2}\}. \tag{3}
\]
The first bound is Hölder continuity of $j_p$; the second is scalar Taylor for $|x_i|\ge 2\varepsilon\|V_i\|_\infty |x_{\hat i}|$, and follows from the first otherwise (interpret an infinite right factor at $x_i=0$ in the usual bounding sense). On an outer band where the ratio $\varepsilon\|V_i\|_\infty |x_{\hat i}|/|x_i|$ is uniformly small, the relative Taylor error in
\[
 R_{\varepsilon,i}(x)=\tfrac{p-1}{2}\varepsilon^2
               |x_i|^{p-2}E(V_i\cdot x)^2\, [1+O(\varepsilon\|V_i\|_\infty |x_{\hat i}|/|x_i|)]
\tag{4}
\]
follows by integrating the scalar second derivative; if the squared expectation vanishes both remainders vanish.

Thus the relative primal deficit is $O(\varepsilon^2)$ for every $p>1$ by integrability of $|x_i|^{p-2}$ against $e^{-\Phi_0}dx$. Also $\delta_\varepsilon\le C\varepsilon^p G_0$ and $0\le e^{\delta_\varepsilon}-1-\delta_\varepsilon\le \delta_\varepsilon^2e^{\delta_\varepsilon}/2$. In all polar limits below it is legitimate to integrate $\delta_\varepsilon e^{-G_0}$ instead of $(e^{\delta_\varepsilon}-1)e^{-G_0}$: the error is bounded by $C\varepsilon^p\int R_\varepsilon(j_q(y))G_0(y)e^{-G_0(y)/2}\,dy$. The integrated upper estimates below apply unchanged with this faster-than-polynomial weight and give respectively $O(\varepsilon^{2p-1})$, $O(\varepsilon^2\log(1/\varepsilon))$, or $O(\varepsilon^2)$ inside the error bound.

## 3. The singular regime: one-coordinate profile and its exact energy

Suppose $p<3/2$. Fix $i$, fix $y_{\hat i}$ with no zero coordinates, write $b=j_q(y_{\hat i})$, and put $y_i=\varepsilon^{p-1}s$. Let $Z=V_i\cdot b$ and $A_Z(t)=E|t+Z|^p/p$. Then
\[
 \varepsilon^{-p}\delta_\varepsilon(\varepsilon^{p-1}s,y_{\hat i})
   \longrightarrow h_Z(s):=|s|^q/q-A_Z^*(s).
\tag{5}
\]
Indeed the optimizers converge to $(0,b)$ by uniform convergence on compact sets and coercivity. By (2)–(3) the scaled coordinate $x_i^\varepsilon/\varepsilon$ is bounded: the scalar $i$th Bregman loss divided by $\varepsilon^p$ equals $|t|^p/p-st+|s|^q/q$ at $t=x_i^\varepsilon/\varepsilon$. In the gap in (2), keep the $i$th full term and use nonnegative other terms. Taking subsequences in $t$ gives the lower bound in (5). For the upper bound evaluate the optimizer expression at $(\varepsilon t,b)$: on the other coordinates, the Bregman loss vanishes and their remainders are $O(\varepsilon^2)$ since $b$ has no zero coordinates. Minimize over $t$.

For fixed $M$, integrate on $\{|y_i|\le M\varepsilon^{p-1}\}$ using (5) and the global bound $C\varepsilon^p G_0$. A simultaneous pair of such bands has integrated gap $O_M(\varepsilon^{3p-2})=o(\varepsilon^{2p-1})$. On the complement of all bands, bound each term by (3) and change only $y_i=\varepsilon^{p-1}s$. After taking out $\varepsilon^{2p-1}$, the remaining $s$-bound is
\[
 C|b|^p\min\{1,(|j_q(s)|/|b|)^{p-2}\},
\]
zero for $b=0$. Its tail exponent $(p-2)/(p-1)<-1$ makes it integrable, with total $s$-integral $O(|b|^{2p-1})$. Integrability over $y_{\hat i}$ is immediate; the tail $|s|>M$ tends to zero after integration. These arguments also prove the needed upper estimate in §2. Send $M\to\infty$ to obtain the sum over $i$ of the integrated profiles.

Here the one-dimensional profile simplifies exactly:
\[
 \int_\mathbb R h_Z(s)\,ds=\kappa_p E|Z-Z'|^{2p-1}. \tag{6}
\]
To prove it set $g_0=j_p$, $g(t)=E j_p(t+Z)$. Both are the increasing derivatives of the respective strictly convex potentials. For fixed $s$,
\[
 h_Z(s)=\int_{\mathbb R}[(s-g_0(t))_+-(s-g(t))_+]\,dt .
\]
This follows by integrating the derivatives from a common left endpoint, using that $A_Z(t)-|t|^p/p=O(|t|^{p-2})$ at both tails by boundedness and centering. Also $g-g_0=O(|t|^{p-3})$ at both tails and its integral is zero by this same potential difference. When integrating $s$ from $-M$ to $M$, add the affine correction $Mb-M^2/2$ to the integrated function of $b=g$ or $g_0$, which leaves the difference of $t$-integrals unchanged. The resulting function equals $b^2/2$ for $|b|\le M$ and has derivative $\max(-M,\min(M,b))$. Its difference at $g_0(t),g(t)$ is bounded by $|g-g_0|\max(|g|,|g_0|)$, integrable since its tails are $O(|t|^{2p-4})$. Dominated convergence gives $\int h_Z=\tfrac12\int(g_0^2-g^2)$. In the integrand add and subtract $E g_0(t+Z)^2$; the shift difference integrates to zero, since with $\beta=2p-2<1$ its symmetric interval integral is $O(E Z^2\,T^{\beta-1})$. Thus $\int h_Z=\tfrac12\int\mathrm{Var}(j_p(t+Z))\,dt$. Two independent copies and homogeneity give (6). For the gamma formula one may use Plancherel on $j_p(t+1)-j_p(t)=\int_0^1(p-1)|t+u|^{p-2}du$: the Fourier transform of the derivative kernel is $2\Gamma(p)\sin(\pi p/2)|\xi|^{1-p}$ for unit angular frequency. The remaining cosine integral is $\int_0^\infty(1-\cos t)t^{-2p}dt=\pi/[2\Gamma(2p)\sin(\pi(p-1/2))]$. Dividing the profile integral by $M_q^n$ gives the first line of (1). The primal term is negligible at this scale.

## 4. The critical logarithm

Now $p=3/2$. In coordinates $y=j_p(x)$ the reference dual law is proportional to $\exp(-\sum_j |x_j|^p/q)\prod_j (p-1)|x_j|^{p-2}dx_j$. By (3), the band $|x_i|\le K\varepsilon |x_{\hat i}|$ contributes $O_K(\varepsilon^2)$ to the integrated $R_{\varepsilon,i}$. On the remainder (4) has relative error $O(1/K)$ and the $i$th integrand contains $|x_i|^{2p-4}=|x_i|^{-1}$. On $K\varepsilon|x_{\hat i}|<|x_i|\le |x_{\hat i}|$ its integral, divided by $\log(1/\varepsilon)$, tends to 2 for fixed nonzero $x_{\hat i}$ and is bounded by twice the logarithmic endpoint ratio. Above $|x_{\hat i}|$ the integral is bounded without a logarithm (bound $|x_i|^{p-2}|x_{\hat i}|^2$ by $|x_i|^p$). Thus $R_\varepsilon(j_q(y))$ has the exact integrated coefficient in line 2 of (1) before taking the optimizer difference, by dominated convergence and then $K\to\infty$. The factor is $(p-1)^2$, from Taylor, the one-coordinate Jacobian, and the two signs.

To prove this upper coefficient is attained by $\delta_\varepsilon$, fix $0<a<1$ and restrict to the common outer region $|x_i^0|\ge\varepsilon^a |x^0|$ for every $i$. The integrated Taylor remainders there give exactly $a$ times the same coefficient: for fixed $x_{\hat i}$ with every coordinate nonzero, the other outer inequalities are automatic for sufficiently small $\varepsilon$ when $|x_i|\le |x_{\hat i}|$, and the $i$th lower endpoint is $\varepsilon^a|x_{\hat i}|/(1-\varepsilon^{2a})^{1/2}$. The same logarithmic integration and domination apply.

The optimization correction on this region is negligible. By (2) and $R_\varepsilon(x^0)\le C\varepsilon^p|x^0|^p$, each minimizing coordinate $x_i^\varepsilon$ is within $|x_i^0|/2$ of $x_i^0$ for all sufficiently small $\varepsilon$ depending on $a$: otherwise the corresponding scalar Bregman loss is at least $c_p|x_i^0|^p$. On that segment all shifted coordinates are comparable to $|x_i^0|$. Centering gives
\[
 \nabla^2\Phi_\varepsilon\succeq c\,\operatorname{diag}(|x_i^0|^{p-2})
\]
there, since the expected outer product of $e_i+\varepsilon V_i$ dominates $e_i e_i^\top$. Hence the advantage of optimizing rather than evaluating at $x^0$ is at most $C\sum_j |x_j^0|^{2-p}|\partial_jR_\varepsilon(x^0)|^2$. The centered scalar Taylor bound on $\partial_iR_{\varepsilon,i}$ is $C\varepsilon^2|x^0|^2|x_i^0|^{p-3}$; for $\partial_jR_{\varepsilon,i}$, $j\ne i$, use $C\varepsilon^2|x^0||x_i^0|^{p-2}$ by $EV_{ij}=0$. This bounds the advantage by $C\varepsilon^4|x^0|^4\sum_i |x_i^0|^{p-4}$. It integrates to $O(\varepsilon^{4-2a})$: for $|x_i|\le|x_{\hat i}|$, the relevant scalar integral of $|x_i|^{-3}$ starts at $\varepsilon^a|x_{\hat i}|$ and leaves a factor $O(\varepsilon^{-2a}|x_{\hat i}|^2)$ after including $|x|^4$; the larger-coordinate region is integrable without loss. Thus the optimizer loss is $o(\varepsilon^2\log(1/\varepsilon))$. By nonnegativity on the rest of space and $a\uparrow1$, the exact critical coefficient follows, again with negligible primal contribution.

## 5. The ordinary quadratic regime

For $p>3/2$, (4) holds pointwise at almost all $x=j_q(y)$. The evaluation versus optimization error is $O_y(\varepsilon^4)$ there, by the same bounded-local Hessian inverse argument (alternatively local strong convexity and $\nabla R_\varepsilon=O_y(\varepsilon^2)$). The bound $\sum |x_i|^{p-2}|x_{\hat i}|^2$ from (3) is integrable for the reference dual law exactly when $p>3/2$. It is always integrable for the primal law. Dominated convergence therefore gives the difference of two quadratic coefficients. Under either product law, symmetry kills mixed coordinate products in $E(V_i\cdot x)^2$. The primal scalar product is $E|X_p|^{p-2} E X_p^2$ for density $e^{-|x|^p/p}/M_p$, and the dual one is $E|\Xi_1|^{p-2}E\Xi_1^2$. Direct gamma integration gives $A_{\mathrm p},A_{\mathrm d}$ as above.

For explicit strictness let $b=1/p\in(1/2,2/3)$. The ratio of the two gamma expressions is 1 at $b=1/2$; its logarithmic derivative is
\[
  \frac{2(2b-1)}{b(1-b)(3b-1)}
  +3\{\psi(b)-\psi(3b-1)+\psi(1-b)-\psi(2-3b)\},
\]
where $\psi=\Gamma'/\Gamma$. The bracket is nonnegative since $\psi'$ is decreasing and the two comparison intervals have equal widths, with $[2-3b,1-b]$ to the left of $[b,3b-1]$. Thus $A_{\mathrm d}>A_{\mathrm p}$. Strictness in the other two regimes follows directly from independence and the everywhere-positive density of the remaining dual coordinates.
