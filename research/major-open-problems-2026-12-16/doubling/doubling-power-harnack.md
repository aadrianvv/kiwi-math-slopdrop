# A same-time power Harnack inequality under nonnegative Ollivier curvature

**Theorem.** Let $P$ be an irreducible Markov kernel on a finite or countable vertex set, with symmetric off-diagonal support, nearest-neighbor distance $d$ on that support graph, and $\kappa=\inf_{x\sim y}P(x,y)>0$. Write $Q=(I+P)/2$ and assume $W_1(Q_x,Q_y)\le1$ on each edge. No invariant measure or reversibility is needed. For
\[
       P_t=\exp(t(P-I)),\qquad p\ge 1+1600/\kappa ,
       \qquad \Psi_t(r)=r/\sqrt t+r^2/t,
\]
every $x,y$, every $t>0$, and every nonnegative $f$ satisfy
\[
       \boxed{\ (P_t f(x))^p\ \le\
         \exp\big((p-1)\Psi_t(d(x,y))\big)\, P_t(f^p)(y).\ } \tag{1}
\]
In particular $p=1+1600D$ works for ordinary simple random walk of maximum degree $D$ with the indicated curvature. For a singleton the conclusion is Jensen. No attempt is made to optimize 1600.

## 1. A reserved jump

Let $R=(I+Q)/2$, so $4(R-I)=P-I$. For $x\ne y$ at distance $r$, couple $R_x,R_y$ by a law $\pi$ of $(x',y')$ with $\mathbb E_\pi d(x',y')\le r$, by curvature, the triangle inequality along a shortest path, and mixing with the holding coupling. Put $z$ one step from $y$ towards $x$ on a shortest path. We can ensure that
\[
                   \pi(x,z)=R(y,z)\ge\kappa/4=:\rho .
\]
Indeed $\pi(x,y)\ge1/2$ because both holding masses are at least $3/4$. Transfer all mass of $(a,z)$, $a\ne x$, along with equal mass of $(x,y)$, into $(x,z),(a,y)$. The cost does not increase since $d(x,z)=r-1$ and $d(a,y)\le d(a,z)+1$. All affected sets are finite. In every jump, $|d(x',y')-r|\le2$.

## 2. A two-point differential inequality

First take $0<m\le f\le M<\infty$, let $\epsilon=1/(p-1)$, $q=1+\epsilon=p\epsilon$, and set
\[
 H_t=P_t f,\quad K_t=P_t(f^p),\qquad
 u_t(x,y)=H_t(x)^q/K_t(y)^\epsilon .
\]
All derivatives below exist because the generator is bounded on bounded functions, and $u$ is bounded above and below by positive constants. At $x=y$, $u_t(x,x)\le1$ by Jensen. At $x\ne y$, suppress $t$ and write $u'=u(x',y')$, $A=H(x')/H(x)$, $B=K(y')/K(y)$. Then
\[
  \partial_t u/(4u)=\mathbb E_\pi(qA-\epsilon B-1),\qquad
  qA-\epsilon B\le A^q/B^\epsilon=u'/u
\]
by the tangent line to $s^q$ at 1. Retain the **exact** contribution of a submass $\rho$ at the reserved jump. There $A=1$ and $B=(u/u')^{1/\epsilon}$. Writing $\pi_0=\pi-\rho\delta_{(x,z)}$, we get
\[
 \tfrac14\partial_t u(x,y)\le
 \sum\pi_0(x',y')\big(u'-u(x,y)\big)
       +\rho\,J(u(x,y),u(x,z))=:\mathcal D u(x,y),             \tag{2}
\]
where $J(v,w)=\epsilon v[1-(v/w)^{1/\epsilon}]$. This function is increasing in its second argument, with $\partial_v J\le\epsilon$ everywhere on the positive quadrant. The choice of $\pi$ can be fixed separately for every pair and does not depend on $t$ or $f$.

## 3. An explicit supersolution

Write $F(t,r)=\exp(\Psi_t(r))$, also viewed as a function of the pair. For $r\ge1$ put
\[
        a=\Psi_t(r)-\Psi_t(r-1)=1/\sqrt t+(2r-1)/t>0 .
\]
When (2) is evaluated on $F$, the exact reserved term instead of its linear upper bound subtracts from $\mathbb E_\pi (F'-F)$ the quantity
\[
 \rho F\big(\epsilon e^{a/\epsilon}+e^{-a}-q\big)
      \ \ge\ \frac{\rho F a^2}{8\epsilon}e^{a/(2\epsilon)}.       \tag{3}
\]
In fact $e^{-a}\ge1-a$ and $e^v-1-v=\int_0^v(v-s)e^s\,ds\ge v^2 e^{v/2}/8$ for $v\ge0$.

For $h=d(x',y')-r$, the exponent change is
\[
 b=h(1/\sqrt t+2r/t)+h^2/t .
\]
Here $|h|\le2$, $\mathbb E h\le0$, $1/\sqrt t+2r/t\le2a$, $1/t\le a$, and $1/t\le a^2$. Consequently $|b|\le8a$, $\mathbb E b\le4a^2$, and
\[
 \mathbb E_\pi (F'-F)/F\le 4a^2+32a^2 e^{8a},
 \qquad -\partial_t F/F=r/(2t^{3/2})+r^2/t^2\le \tfrac32a^2 .
\]
Since $\epsilon\le\kappa/1600$, $\rho/(8\epsilon)\ge50$ and $1/(2\epsilon)\ge8$. It follows from (3) that $\mathcal D F\le\frac14\partial_t F$ at every off-diagonal pair and every positive time.

## 4. Comparison, also on infinite graphs

At small positive times $F(t,r)\ge\sup u$ for all $r\ge1$; $F(t,0)=1$ dominates the diagonal. Fix such an initial time $t_0$ and a finite terminal time $T>t_0$. Set
\[
                 W(t)=\sup_{x,y}(u_t(x,y)-F(t,d(x,y)))_+.
\]
It is a bounded measurable function by countability. Wherever $u-F>0$, the pair is off the diagonal and $1\le F\le u\le C_0$ for fixed $C_0$. There $\mathcal D u-\mathcal D F\le C W(t)$ uniformly: the linear terms have this bound directly, and for $J$ first increase $v$ from $F$ to $u$ at fixed second argument, then apply monotonicity in $w$ and the bounded derivative for $1\le w\le C_0$ if the second argument also increases (its reference value at $r-1$ is at least 1 and at most $F$). Thus $\partial_t(u-F)\le4CW(t)$ on each positive interval. Integrating from its left endpoint, where $u-F=0$ or the initial condition applies, gives $W(t)\le4C\int_{t_0}^t W(s)\,ds$. Grönwall proves $u\le F$. Raising this to $1/\epsilon$ gives (1). For a fixed bounded truncation of $f$, add a positive constant and then let it decrease to zero by bounded convergence. Remove the truncation by monotone convergence.

## 5. Consequences and prior separation

By Jensen applied to $f^{1/p}$ and (1), every bounded $f$ bounded below by a positive constant satisfies
\[
                P_t\log f(x)\le \log P_t f(y)+(p-1)\Psi_t(d(x,y)).       \tag{4}
\]
Equivalently this bounds the relative entropy of the transition laws. In fact (1) bounds their Rényi divergence of order $q=p/(p-1)$ by $(p-1)\Psi_t(r)$ by duality. The short-distance term $r/\sqrt t$ in this estimate is **not** $r^2/t$.

The reserved jump and coupling perspective are prior: see [Bai–Cheng–Hua, §§2–3](https://arxiv.org/pdf/2612.13096#page=4) for prescribed jumps (with attribution to Zhou) and an extra drift/change of law used for positive Liouville, based on the nonnegative-Ollivier coupling machinery. [Münch, Theorem 2.5.1 and §3.4](https://arxiv.org/pdf/1907.13514#page=16) gives a sup-norm reverse Poincaré estimate and a Harnack inequality for eigenfunction gradients, not formula (1). [Ding–Liu–Zhou, Theorems 1.1–1.2](https://arxiv.org/pdf/2611.02010#page=3) give volume doubling and a stronger purely quadratic log-Harnack cost under the distinct Bakry–Émery $\mathrm{CD}(0,\infty)$ hypothesis (and extensions with a curvature lower bound). Their doubling proof uses estimates on a modified heat flow as well; the present result does not simply supply those estimates. The contribution is the nonlinear reserved-jump supersolution yielding (1) from Ollivier contraction, not the existence of that jump or the general concept of power Harnack inequalities. No doubling, displacement or scale-invariant positive harmonic gradient bound is asserted here. Targeted prior search remains provisional.
