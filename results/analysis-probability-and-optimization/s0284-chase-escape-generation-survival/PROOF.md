# Reaching high generations in chase–escape and birth-and-assassination

**Theorem.** In chase–escape on the rooted \(d\)-ary tree with integer \(d\ge2\), start with the root infected and one recovered vertex attached to it at time zero. Let \(Z_n\) count the vertices ever infected at level \(n\), and put
\[
  \lambda_c=2d-1-2\sqrt{d(d-1)},\qquad \rho_\lambda=\frac{4d\lambda}{(1+\lambda)^2}.
\]
For \(0<\lambda<\lambda_c\) there is a strictly positive finite \(C_\lambda\) such that
\[
                \mathbb P(Z_n>0)\sim C_\lambda\,\rho_\lambda^n n^{-3/2}.       \tag{1}
\]
At \(\lambda=\lambda_c\),
\[
         \log\mathbb P(Z_n>0)\sim-\big[3(1-1/d)\pi^2\big]^{1/3} n^{1/3}.      \tag{2}
\]
Both hold also for the annealed process on a Galton–Watson tree of mean \(d>1\) whose offspring has some \(1+\varepsilon\) moment. At every fixed subcritical rate, conditional on \(Z_n>0\), the entire finite point measure of generation-\(n\) reserves converges weakly to a nonempty finite point process, a quasi-stationary law for the killed reserve process. Its population has a finite mean and the conditional means converge. In birth-and-assassination under the interior service tilt hypothesis of the [calendar crossover companion](aldous-bandyopadhyay-birth-assassination-calendar-crossover.md), the subcritical asymptotic and all these conditional-limit conclusions hold with \(\rho_\lambda=\lambda/\lambda_c\).

**Exact prior scope.** Equations (1) and (2) are the two parts of [Kortchemski's published §2.4, PDF pp. 16–17](https://igor-kortchemski.perso.math.cnrs.fr/articles/preypredatortree.pdf#page=16) (also [arXiv v2, PDF p. 14](https://arxiv.org/pdf/1312.4933v2#page=14)). The [superseded December 2013 v1, Theorems 5–6 and proof, PDF pp. 5–6 and 10–12](https://arxiv.org/pdf/1312.4933v1#page=10) asserted the chase–escape asymptotics by applying an independent-displacement branching theorem with a random starting shift. The revised publication derives the correct shared-parent recovery displacement and explicitly lists both results as conjectures; using the one-path displacement law does not give independent siblings. The last paragraph of the published §3, PDF p. 18, also proposes the corresponding birth-and-assassination high-generation result and notes the countably infinite underlying reproduction there. The critical birth-and-assassination result is in the calendar companion. The fixed-degree, independent-displacement survival equivalent is due to [Aïdékon–Jaffuel](https://doi.org/10.1016/j.spa.2011.04.006); [Durrett–Junge–Tang, §2.2](https://arxiv.org/pdf/1807.05594#page=6) obtain the one-path probability estimate and hence the order of the *expected count*, not the probability of a nonempty generation. The related continuous-time Brownian quasi-stationary limit is established by [Berestycki–Liu–Mallein–Schweinsberg](https://www.math.univ-toulouse.fr/~bmallein/publications/yaglomBbmAbs.pdf). No total-progeny equivalent or graph-wide claim is made.

## 1. Killed-walk input

Let \((D_i)\) be the displacement family after rescaling reserve so that
\[
 \rho=m(1)<1,\quad m(\theta)=\mathbb E\sum_i e^{\theta D_i},\quad m'(1)=0.
\]
Assume \(m\) is finite on a neighborhood of 1, the probability measure \(m(1)^{-1}\mathbb E\sum_i e^{D_i}\mathbf1_{\{D_i\in\cdot\}}\) has bounded density and positive variance \(\sigma^2\), and \(\mathbb E(\sum_i e^{\theta D_i})^{1+\eta}<\infty\) for suitable \(\theta<1\) close to 1 and some \(\eta>0\). We will choose the latter parameters so that
\[
     \xi=(1+\eta)\theta<1,\qquad r_*:=m(\theta)^{1+\eta}/\rho<1.          \tag{3}
\]
It suffices that the moment is available at \(\theta=1-\epsilon,\ \eta=\epsilon/2\) for all sufficiently small \(\epsilon>0\), because \(m(1-\epsilon)/m(1)=1+O(\epsilon^2)\). Different parent families are independent; siblings need not be. At every nonnegative start \(x\) only finitely many children satisfy \(x+D_i\ge0\), almost surely.

Write \(A\) for the one-generation positive first-moment operator with killing at zero, \(X\) for the centered exponentially tilted random walk, and \(p_m^+(x,y)\) for its killed transition density. Repeated exponential tilting gives
\[
              A^m f(x)=\rho^m e^x\int_0^\infty p_m^+(x,y)e^{-y} f(y)\,dy
                   \quad(m\ge1).
\]
The usual renewal functions \(V^-,V^+\) of strict descending and ascending heights are normalized by including the zero-height initial renewal. [Caravenna–Chaumont, Theorem 5.1, (5.2)](https://fcaraven.github.io/download/papers/carcha2-final.pdf#page=13) gives
\[
       m^{3/2}p_m^+(x,y)\longrightarrow \frac{V^-(x)V^+(y)}{\sigma\sqrt{2\pi}}
                     \quad(x,y\text{ fixed, }x\ge0,\ y>0).
\]
Both their norming and density hypotheses apply: the centered law has finite nonzero variance and bounded one-step density. The strict killed law after time zero equals the weak one by absolute continuity. The useful global upper bound is \(p_m^+(x,y)\le C(1+x)(1+y)(m+1)^{-3/2}\). For this, split the walk into three consecutive blocks of comparable lengths, retain killing only in the first and last, and use the unrestricted density upper bound \(C/\sqrt m\) in the middle. By reversing the final block its mass is a survival probability for the reflected walk from \(y\). Each outer probability is bounded by the initial height plus one times \(C/\sqrt m\), by the standard survival bound, e.g. [Grama–Xiao, (2.23)](https://arxiv.org/pdf/2110.05123#page=19). The finitely many small block lengths are covered by the bounded one-step density. Consequently with
\[
                   \mu(f)=\frac{1}{\sigma\sqrt{2\pi}}
                               \int_0^\infty e^{-y}V^+(y)f(y)\,dy,
\]
for every measurable \(|f(y)|\le C_f e^{\xi y}\) with \(\xi<1\),
\[
 \frac{A^m f(x)}{\rho^m m^{-3/2}}\longrightarrow
             e^xV^-(x)\mu(f),\qquad
 |A^m f(x)|\le C'_\xi C_f e^x(1+x)\rho^m(m+1)^{-3/2}.                 \tag{4}
\]
The upper bound includes \(m=0\) after enlarging its constant.

## 2. A small marking argument prevents cancellation in the survival constant

For any Borel \(g:[0,\infty)\to[0,a]\), \(0\le a\le1\), let \(q_n(g;x)\) be the chance of at least one mark at generation \(n\), independently marking an endpoint \(v\) with probability \(g(X_v)\). This definition uses the actual killed genealogy, and \(q_0(g;x)=g(x)\). Write \(q_j=q_j(g;\cdot)\) and define \(\mathcal D(f)=Af-\mathbb E[1-\prod_i(1-f(x+D_i))]\), the product over actual children from \(x\). The recursion and its exact iteration are
\[
 q_{j+1}=Aq_j-\mathcal D(q_j),\qquad
             q_n=A^n g-\sum_{j=0}^{n-1}A^{n-1-j}\mathcal D(q_j).
                                                                  \tag{5}
\]
For numbers \(z_i\in[0,1]\), the defect in the conditional union bound is nonnegative and at most \(\min\{\sum z_i,(\sum z_i)^2/2\}\le(\sum z_i)^{1+\eta}\) for \(0<\eta<1\). Also \(q_j(x)\le a e^{\theta x}m(\theta)^j\), by dropping killing and upper bounding the terminal count by its \(e^{\theta X_v}\)-weighted count on nonnegative endpoints. The sibling moment and (3) therefore give
\[
            0\le\mathcal D(q_j)(x)
              \le C a^{1+\eta}e^{\xi x}\,\rho^j r_*^j .              \tag{6}
\]
By (4), after division by \(\rho^n n^{-3/2}\), the terms of (5) with \(j\le n/2\) are dominated by a constant times \(a^{1+\eta}r_*^j\), and the rest have total at most \(C_x a^{1+\eta} n^{3/2}\sum_{j>n/2}r_*^j=o(1)\). Hence
\[
  \frac{q_n(g;x)}{\rho^n n^{-3/2}}\longrightarrow e^xV^-(x)Q(g),
 \quad
 Q(g)=\mu(g)-\sum_{j\ge0}\rho^{-j-1}\mu(\mathcal D(q_j(g;\cdot))).      \tag{7}
\]
This series converges absolutely and its total correction is nonnegative and \(O(a^{1+\eta})\). For the constant function \(g=a\) it follows that \(Q(a)=a\mu(1)+O(a^{1+\eta})>0\) for all sufficiently small \(a>0\). Since \(q_n(1;x)\ge q_n(a;x)\), the survival amplitude \(Q(1)\) is strictly positive. It is finite by \(q_n(1;x)\le A^n1(x)\). Thus (1) holds from zero with \(C_\lambda=V^-(0)Q(1)\) and analogously from any fixed initial reserve.

Given a nonempty generation, let \(\mathcal Z_n\) be its counting measure on \([0,\infty)\). For \(f\) bounded, continuous, nonnegative the conditional Laplace functional tends by (7) to \(1-Q(1-e^{-f})/Q(1)\). These functionals determine the limit: by (4) and (7) the conditional expected number of points is uniformly bounded and the expected number outside \([0,R]\) is \(O(\int_R^\infty(1+y)e^{-y}dy)\). This yields tightness on the space of finite counting measures with its weak topology. Every limit is nonempty since total mass is continuous and integer-valued. The conditional limits do not depend on the fixed starting reserve.

The uniform bounds used in (5) also give \(\mathbb E[aZ_n-1+(1-a)^{Z_n}]\le C_x a^{1+\eta}\rho^n n^{-3/2}\) for all \(a\in[0,1]\). Taking \(a=2/k\) for \(k\ge2\) gives a conditional \(O_x(k^{-1-\eta})\) upper bound for the population tail, because the expression in brackets is at least one on \(Z_n\ge k\). In particular the conditional means converge, and the limit's first-moment measure is \(\mu(dy)/Q(1)\) by (4).

For the two offspring laws below the reserve transition kernel on finite counting measures is weakly continuous: couple converging finite parent configurations using the same families for the converging list of parent positions; the number of labels in the list is eventually constant. Only finitely many potential children lie above the slightly perturbed reserve boundary, and almost surely none lies exactly on it, using the continuous age laws. The accepted children and their positions thus converge. It follows using (7) that the limiting law is quasi-stationary: for any bounded continuous test \(F\) vanishing on the empty measure, use the Markov property from \(\mathcal Z_n\) to \(\mathcal Z_{n+1}\) and \(\mathbb P(Z_{n+1}>0)/\mathbb P(Z_n>0)\to\rho\) to obtain \(\mathbb E_{\rm lim} P F=\rho\,\mathbb E_{\rm lim}F\). This is the killed generation process, not the original continuous-time configuration.

## 3. Application to the two models

For birth-and-assassination, start at normalized reserve zero. In the companion's notation \(D_i=u(S-y_i)\) for Poisson ages \(y_i\) of rate \(\lambda\), so \(m(\theta)=\lambda M(u\theta)/(u\theta)\). Thus \(m(1)=\lambda/\lambda_c\), \(m'(1)=0\), and the tilted displacement is \(u(\widehat S-Y)\) with independent \(Y\) exponential of rate \(u\). Its density is bounded by one (it is a convolution with the negative of a unit exponential). The sibling moment required for (6) is bounded by \(\mathbb E e^{u\xi S}\) times the \(1+\eta\) moment of \(\sum_i e^{-u\theta y_i}\), which is finite by the Poisson second-moment formula. This verifies all hypotheses even for the infinite reproduction point process.

For chase–escape use the exact coupling of [Kortchemski, Theorem 1 and Corollary 2, PDF pp. 4–5](https://igor-kortchemski.perso.math.cnrs.fr/articles/preypredatortree.pdf#page=4). The reserve is the parent's recovery time minus its child's potential infection time. On the root, the artificial parent's recovery is zero, so the initial reserve is zero, not an independent extra exponential. A parent has its own recovery delay \(E\sim\operatorname{Exp}(1)\), and children have independent infection delays \(Y_i\sim\operatorname{Exp}(\lambda)\). These marks are independent of its offspring \(U\); the *same* \(E\) enters every sibling displacement. For \(\alpha=(1-\lambda)/2>0\) take \(D_i=\alpha(E-Y_i)\), so
\[
                   m(\theta)=\frac{d\lambda}
                                  {(1-\theta\alpha)(\lambda+\theta\alpha)}.
\]
It has \(m(1)=\rho_\lambda\), \(m'(1)=0\). Under tilt both exponential marks for the selected edge have rate \((1+\lambda)/2\), independently, and \(U\) is size-biased independently of those marks. The centered step is therefore \(v_\lambda\) times the difference of two independent unit exponentials, where \(v_\lambda=(1-\lambda)/(1+\lambda)\). This density is bounded. The sibling sum is at most \(Ue^{\theta\alpha E}\), with finite \(1+\eta\) moment because \(U\) has such a moment and \(\xi\alpha<1\). This proves (1) and the conditional limits, including on an annealed Galton–Watson tree. For example its tilted ascending renewal function is \(V^+(y)=1+y/v_\lambda\), by the exponential overshoot memorylessness, so the limiting first-moment measure has density proportional to \(e^{-y}(1+y/v_\lambda)\).

For clarity the critical moving-strip argument from [calendar crossover, §§2–3](aldous-bandyopadhyay-birth-assassination-calendar-crossover.md) is valid also for this sibling law. It even gives a finite-window statement: if \(\lambda\to\lambda_c\) and \(-n^{2/3}\log\rho_\lambda\to a\in\mathbb R\), then \(n^{-1/3}\log\mathbb P(Z_n>0)\to-b(a)\) with \(\int_0^{b(a)} x^2/(a x^2+\pi^2v_{\lambda_c}^2)\,dx=1\). Here are all changes in that proof. The tilted increments are a fixed centered Laplace walk rescaled by \(v_\lambda\to v_{\lambda_c}>0\), so the block Brownian bounds and positive initial run hold uniformly. In the lower count prune families when \(E>L\log n\) or when \(U>n^L\), using a sufficiently large fixed \(L\). Under the spine law the first probability is exponentially small in \(L\log n\), and the second is \(O(n^{-L\varepsilon})\) by size bias and the offspring moment. Each \(O(n^{2/3})\)-step comparison block loses only \(o(1)\) under those cutoffs. The pruned sibling square \((\sum_i e^{D_i})^2\) is bounded by \(n^{2L(1+\alpha)}\). Thus the first-crossing and pair-split estimates there hold with \(c=\pi^2v_{\lambda_c}^2\), and all other terms are unchanged. At the critical root, \(v_{\lambda_c}^2=1-1/d\) by \(4d\lambda_c/(1+\lambda_c)^2=1\); taking \(a=0\) gives (2).

## Reviewed companion from the December campaign

Calendar crossover already ranked with K0553. Reviewed distinct stationary tilted finite-variance endpoint and logarithmic outer/eternal rate companion, Bordenave 2014 stronger exp-service prior; not separate rank. See [aldous-bandyopadhyay-birth-assassination-calendar-crossover](aldous-bandyopadhyay-birth-assassination-calendar-crossover.md); [aldous-bandyopadhyay-birth-assassination-outer-supercritical-stationary-endpoint](supporting/aldous-bandyopadhyay-birth-assassination-outer-supercritical-stationary-endpoint.md).
