# The moving-target crossover for conditioned surface areas

This companion uses the localization, Gaussian comparison by characteristic functions, and two-copy geometry of [LP-PHASE](LP-PHASE.md), and the moment argument of [RARE-LP §5](RARE-LP.md#5-moment-control-under-rare-conditioning). It treats the two regimes complementary to [RARE-ABSORPTION](RARE-ABSORPTION.md) and [RARE-LP](RARE-LP.md). This does not assert conditioning on null events.

## 1. Result

Use the globally $C^2$ positively curved body $K$ with a fixed contact $0\in\partial K$ and strictly positive continuous probability density $g$ on $K$. Put $d=D+1\ge2$, $a=n^{-1/(D+2)}$. Use inward coordinates at zero and take
$$
 c_n=(0,\delta_n),\qquad \delta_n\downarrow0,\qquad
 \tau_n=\delta_n/a^2 .
$$
Monotonicity of $\delta_n$ is unnecessary. For Poisson sampling of intensity $ng$ or $n$ iid observations, condition the unaugmented hull $P_n$ on $E_n=\{c_n\in P_n\}$. We study
$$
 A_{p,n}=\sum_{F\ {\rm facet\ of}\ P_n}
             |F|_D\operatorname{dist}(c_n,\operatorname{aff}F)^{1-p}.
$$
The body is not shifted in the sampling procedure. We use any fixed finite family of distinct $p\in[0,1]$ and subtract the respective **conditional means**. Write $q_p=1-p$, $\gamma_p=p$ for $p<1$, $\gamma_1=0$. Use the regular, critical, and singular classes $4\gamma_p<D$, $4\gamma_p=D$, $4\gamma_p>D$ of LP-PHASE. There is at most one critical coordinate, and $p=0,1$ are both regular.

**Theorem.** In each regime below, after division by its indicated coordinate scales $s_p$, the centered conditional vector converges jointly in distribution and all fixed joint moments. Its limiting covariance is positive definite, and the regular, critical and singular blocks are mutually independent. In both regimes the regular block has $s_p=a^{D/2+2}$ and the Gaussian law of LP-PHASE (10). The critical coordinate has the Gaussian law of LP-PHASE (12) with the scale specified below.

* **Finite window:** $\tau_n\to\lambda\in(0,\infty)$. The critical scale is $a^{D/2+2}\sqrt{\log(1/a)}$. For singular exponents the scale is $a^{D+2q_p}$. The singular block is the pinned local Poisson functional at height $\lambda$, conditioned on its unpinned process capturing that height, and recentered after conditioning; see §3. Every singular marginal is non-Gaussian. The probability of $E_n$ tends to a constant strictly between zero and one.
* **Many local patches:** $\tau_n\to\infty$. Put $l=\sqrt{\delta_n}$. The critical scale is $a^{D/2+2}\sqrt{\log(1/l)}$. For singular exponents the scale is
$$
            s_p=a^{D/2+2}l^{D/2-2p}.
 \tag{1}
$$
The singular block is now **Gaussian**, with covariance (6) below. The probability of $E_n$ tends to one, and the same result holds if instead of conditioning one adjoins the target and uses unconditional centering.

For $\tau_n\to0$ the different volume-biased limit and rare-event law are given separately in RARE-LP and RARE-ABSORPTION. No conditioning is possible at zero depth or outside the body, since the event then has probability zero. An exterior **adjoined** point is a different model.

## 2. Moving support and common estimates

First adjoin $c_n$ to the unconditioned sample, defining the facet functional $G_{p,n}$ relative to that point, taken as zero on deficient samples. This agrees with $A_{p,n}$ on $E_n$. We work in the Poisson model until §5. Let $l=\max(a,\sqrt{\delta_n})$ in this section. In the notation of LP-PHASE §§2–3, use boundary charts $x=y+a u-a^2z\nu_y$, where $\nu_y$ is outward. Put $r=|y|$ and replace the support and tangential offset of the reference point by
$$
 h_n(y)=(y-c_n)\cdot\nu_y,\qquad
 t_n(y)=y-c_n-h_n(y)\nu_y .
$$
Uniformly over $y$,
$$
 h_n(y)\asymp r^2+\delta_n,\qquad |t_n(y)|\le C r .
 \tag{2}
$$
Near zero use the quadratic graph, $\nu_y\cdot\nu_0=1+O(r^2)$ and the $O(r)$ projection of $\nu_0$ onto the tangent space at $y$; elsewhere use strict positivity of the original support away from zero.

Set $U_x=(\operatorname{dist}(x,\partial K)/a^2)^{(D+2)/2}$ and, in a small nearest-boundary tube at $y$, put
$$
 b_p(x)=a^{D+2}(r+l)^{-2\gamma_p},\qquad
 w_p(x)=b_p(x)/s_p .
$$
Use $r=1$ outside the tube. The ratios $l/a$ are bounded in the finite window and $l/a\to\infty$ in the many-patch regime. We have
$$
 \|D_xG_{p,n}\|_k\le C_k b_p(x)e^{-c_k U_x},\quad
 \sup w_p\le C,\quad
 n\int w_p^2 e^{-c U_x}g(x)\,dx\le C_c\qquad(k\ge1,c>0).
 \tag{3}
$$
To check the first estimate repeat LP-PHASE (3)–(7) with $h_n,t_n$ in the area expression. On successful guards of scale $R$, for $r+\sqrt{\delta_n}\ge C_1aR$, the support in the expansion stays comparable to $(r+\sqrt{\delta_n})^2$, by (2). The cancellations of projected area and projected slope are unchanged. The quadratic coefficient is
$$
 J_{p,n}=-f_p'(h_n)b+\tfrac12(f_p(h_n)-h_nf_p'(h_n))|w|^2
          +\tfrac12 f_p''(h_n)(t_n\cdot w)^2,
 \qquad f_p(h)=h^{1-p},
 \tag{4}
$$
on a plane $z=b+w\cdot u$, taking $f_1=1$. For $p<1$ the remainder is $O(a^3R^3(r+\sqrt{\delta_n})^{-1-2p})$ by the same scaled differentiation. In the complementary small-support region bound each raw weight by $C(aR)^{2q_p}$ when $p<1$. For $p=1$ the surface-area cancellation works at every depth. This gives the same polynomial guard bounds, dyadic tail estimate and local $L^k$ approximation as in LP-PHASE §2, with the new $b_p$. It also works for boundedly many deterministic additional points in general position and for sample sizes between $n/2$ and $2n$. The remaining bounds follow by integration:
$$
 n\int b_p^2 e^{-cU_x}g(x)\,dx
 \le C a^{D+4}\left(1+\int_0^1(r+l)^{-4\gamma_p}r^{D-1}\,dr\right).
$$
In particular $\sup w_p\to0$ in the regular and critical cases. In the many-patch regime the same holds for all singular exponents, with $\sup w_p=O((a/l)^{D/2})$.

The regular covariance calculation of LP-PHASE §4 is unchanged by dominated convergence, since the support coefficients at fixed $y\ne0$ tend to their original values. In the critical case the graph radius $t<l$ contributes only $O(a^{D+4})$ to the variance. Use $t=l^\xi$, $0<\xi<1$, in the remaining local graph; both $\delta_n/t^2$ and $a/t$ tend to zero, so (4) times $t^{2p}$ tends to exactly the critical kernel in LP-PHASE (11). The pin escapes fixed guard boxes, since its scaled vertical depth in the chart at $y$ is $h_n(y)/a^2$. Thus the limiting variance is LP-PHASE (12) on using $\log(1/l)$, equivalent to $\log(1/a)$ in the finite window. Cross covariance between regular and critical coordinates vanishes in the normalization by (3) and the mixed exponent bound of LP-PHASE §3. These covariance matrices are positive definite by the same insertion responses in LP-PHASE §4. The characteristic-function argument of LP-PHASE §5 applies to every fixed linear combination of these coordinates: its only inputs are convergence of the variance, the moment and truncation bounds in (3), the square integral there, and a vanishing supremum of the normalized envelopes. Hence the regular and critical Gaussian limits hold unconditionally for the adjoined statistics.

## 3. The finite window

Let $\Pi$ be Poisson with density $g(0)$ on the paraboloid region $\mathcal D_0=\{z\ge B_0[u,u]/2\}$. Define
$$
 E_\lambda=\{(0,\lambda)\in\operatorname{conv}\Pi\}.
$$
This can be tested in a finite random box. Use the centered guards of LP-PHASE §2 with $R^2>\lambda+1$ but without the pin. Separation of $(0,\lambda)$ from the sampled hull would give an empty halfspace containing it. The halfspace argument localizes such a separator to $Q_{CR}$, and conversely any separator there works globally. The local full-dimensional hull has the target on its boundary with probability zero by absolute continuity; the test is stable as $\tau_n\to\lambda$. Since guard failure decays exponentially in $R^{D+2}$ and the fixed-box processes can be coupled by intensity restriction, the capture indicator converges jointly with these local processes. The limiting probability is positive by occupying small boxes around a simplex enclosing the target strictly in the domain. It is less than one by leaving the whole finite cap $z\le\lambda$ empty. In the centered-ball case a positive-scale capture limit is also implicit in the radial defect convergence of [Calka, Schreiber and Yukich, Theorem 4.1](https://arxiv.org/pdf/0912.4339#page=22); it is not by itself a new assertion here.

For singular $p$, adjoin $(0,\lambda)$ to $\Pi$ and sum over lower facets with planes $z=b+w\cdot u$ and projected base $T$:
$$
 H_{p,\lambda,R}=\sum |T|_D(\lambda-b)^{q_p}\chi(w/R),\qquad
 X_{p,\lambda}=\lim_{R\to\infty}
       (H_{p,\lambda,R}-\mathbb EH_{p,\lambda,R})
       \quad\text{in }L^2 .
 \tag{5}
$$
Here $\chi$ is a smooth compactly supported normal cutoff equal to one near zero as in LP-PHASE §6. The limit in the theorem is $(X_{p,\lambda}-\mathbb E[X_{p,\lambda}\mid E_\lambda])_p$ under the conditional law given $E_\lambda$.

To check (5), on the finite input replace $0$ by the pin $(0,\tau_n)$ in scaled coordinates. Then $b\le\tau_n$ and the exact scaled area weight is $|T|(\tau_n-b)^{q_p}(1+a^2|w|^2)^{p/2}$. For $R$ large compared with $1+\sqrt\lambda$, the quadratic domain bound and $z\le \tau_n+C R|u|$ confine the cutoff computation to $Q_{CR}$. The same finite-box argument as in LP-PHASE §6, with continuity under perturbation of the deterministic pin in general position, gives $L^2$ convergence of each fixed-cutoff sum under the local coupling. In particular the cutoff sum is bounded at fixed $R$ by projected disjointness and bounded support.

The normalized variance of the tail is $O(R^{D-4p})$ in the limit, exactly as in LP-PHASE (17). Indeed the complement cutoff still eliminates all changes when $r\le c_1aR$ and the guard scale is $c_2R$ with small constants. Its derivatives can be active on the normal expansion path in the large-$r$ region only at $r\asymp aR$. There $r+\sqrt{\delta_n}\asymp aR$ for $R$ large, so the first and second cutoff derivatives cost at most the same powers of $(r+\sqrt{\delta_n})^{-1}$ as in (4). More explicitly, on guards of scale $L$, if $r<C_1aL$ but $r+\sqrt{\delta_n}$ is large compared with $aL$, one may use the direct small-support bound with constants depending on the fixed window, since $\sqrt{\delta_n}=O(a)$ and $L\ge1$. For $r\ge C_1aL$ (taking $C_1$ large compared with the window), the expansion path stays at normal distance comparable to $r$ from the contact normal, so the derivative bounds of LP-PHASE §6 hold verbatim. Integration of (3) outside $r\le c_1aR$ and the guard failure estimate inside it give the stated tail. The centered approximation and Cauchy argument of LP-PHASE §6 prove (5), jointly with the capture test.

The Gaussian characteristic functions of the regular and critical block are asymptotically independent of every bounded local test in each fixed box at zero: apply LP-PHASE (8) and use the vanishing normalized insertion supremum for that block and bounded mean count in the box. By approximation they are independent of $(X_{p,\lambda})_p$ and the capture indicator jointly in the limit. Conditioning on the event of positive limiting probability and subtracting the conditional means therefore gives the claimed joint law. The moment justification is in §5.

**Nondegeneracy and non-Gaussianity after conditioning.** Change to the standard paraboloid by the linear scale of LP-PHASE (19). This replaces $\lambda$ by $\lambda/\ell^2$, with $\ell$ as in that formula, and multiplies the coordinates by fixed positive constants. The proof of cutoff independence just given applies also after changing a cutoff by an invertible linear transformation of slope. Work therefore in the standard domain with fixed positive height, again denoted by $\lambda$.

Use the two-copy perturbation of LP-PHASE §7 at horizontal distance $L\to\infty$. In its translated coordinates the new pin is at $(-e,1/2+\lambda/L^2)$, on the safe far side of the wall. The divided weight on each affected plane now has $\lambda/L^2$ added inside the power. The same strict positivity and upper bounds persist for large $L$ by continuity at a strictly positive support. In the common part require in addition the fixed local boxes around a simplex enclosing $(0,\lambda)$ to be occupied. These have positive probability independent of the perturbation for large $L$, since their translated heights tend uniformly to $1/2$, outside the constrained cap. Thus both copies capture the target, and on an event of probability at least $\exp(-C L^{D+2})$ their differences for all singular coordinates simultaneously lie between positive multiples of $L^{D+2q_p}$. The distinct powers rule out a nontrivial affine relation even after conditioning. If $2(D+2q_p)>D+2$, the union bound on the two conditional marginal tails rules out Gaussianity, as in LP-PHASE §7. More precisely at least one copy must depart from any prescribed common center by half the forced difference, with capture in that copy; the two unconditional probabilities of such a departure together with capture are equal, so their sum bounds the event.

The remaining case is $D=1$, $0<q_p\le1/4$. To realize the standard limiting kernel use the unit disk tangent to zero and unit Poisson density, allowing the constant rescaling of intensity in LP-PHASE §1. For target depth $\delta$ its support relative to the target in the usual angle frame is
$k_\delta=1-(1-\delta)\cos\theta$. The deterministic inequality LP-PHASE (20) holds with $k_\delta$ in place of $k$: use $k_\delta''=1-k_\delta$ and
$$
 (k_\delta')^2=2k_\delta-k_\delta^2-(2\delta-\delta^2).
$$
This adds the nonnegative term $q_p(1-q_p)(2\delta-\delta^2) k_\delta^{q_p-2}$ to the coefficient of the support difference in that proof. Thus every inscribed polygon containing the target has nonnegative deficit relative to the disk with the same target. Hold $\delta=\delta_n$ fixed and increase the intensity parameter $t$ from $n$ to infinity. The proof of (3) for this fixed target at scale $a_t=t^{-1/3}$ gives an absolute add-one bound with $r+\max(a_t,\sqrt\delta)$ in the denominator, hence no worse than with $r+a_t$. The intensity differentiation and integration of LP-PHASE §7 give expected deficit at most $C a^{1+2q_p}$ uniformly in $\delta_n$. Therefore the reference-centered normalized variable is bounded above uniformly, also on capture. This bound passes to the limit and survives conditioning and a further finite translation. Its positive variance rules out a Gaussian law.

## 4. The many-patch regime

Here $l=\sqrt{\delta_n}$ and $a/l\to0$. The target belongs to the ordinary hull with probability tending to one, since boxes enclosing it at horizontal radius comparable to $l$ and depth comparable to $l^2$ have mean count bounded below by $c(l/a)^{D+2}$. The construction uses a small simplex strictly enclosing $(0,1)$ above the common upper quadratic graph, as in LP-PHASE §2.

It remains to calculate the covariance of singular exponents. Parametrize boundary points near zero by graph coordinate $\xi=l T$, $T\in\mathbb R^D$, and write $C_T=1+B_0[T,T]/2$. Then $h_n/l^2\to C_T$ and $t_n/l\to T$ in continuous frames at every fixed $T$. The pin necessarily escapes every fixed guard box by $h_n/a^2\to\infty$. In (4) multiplication by $l^{2p}$ gives the limiting coefficient
$$
 J_{p,T}^\circ(b,w)=-q_p C_T^{-p}
        \left(b+\frac{p}{2C_T}(T\cdot w)^2\right).
$$
The similarly rescaled insertion remainder tends to zero at every fixed guard scale by $a/l\to0$. For $s\ge0$ use the limiting signed sum $L_{p,T}^\circ(s)=\Delta\sum |T_{\rm facet}|_D J_{p,T}^\circ(b,w)$ at insertion $(0,s)$ on the unpinned process on $\mathcal D_0$ with density $g(0)$. As in LP-PHASE §4 use two copies with common fraction $v$ for the covariance. We obtain
$$
 \Gamma^\circ_{p,p'}=g(0)\int_{\mathbb R^D}\int_0^\infty\int_0^1
 \mathbb E\!\left[(L_{p,T}^\circ)^1(s)(L_{p',T}^\circ)^2(s)\right]
 \,dv\,ds\,dT .
 \tag{6}
$$
Indeed after dividing by the two scales in (1), the Jacobian factor $l^D$ in the surface graph cancels with the remaining powers of $l$. For convergence in (6) use the same fixed-box coupling and fourth moments as in LP-PHASE §4. By (3) the integrable domination after expectation is a constant times $(1+|T|)^{-2p-2p'} e^{-c s^{(D+2)/2}}$, since $2p+2p'>D$. The part away from the local graph costs $O(l^{2p+2p'-D})$ and vanishes. For positivity, the linear term in the response to the small wall pyramid of LP-PHASE §4 is $q_p C_T^{-p}H$. These distinct powers of $C_T$ are linearly independent as $T$ varies. Every nonzero combination thus has positive second moment on an open set of chart parameters and depths at common fraction one, and hence a positive integral by continuity in the common fraction and nonnegativity, precisely as for LP-PHASE (13).

For a singular $p$ and a regular or critical $p'$, (3) and the covariance identity give a bound before normalization of
$$
 C a^{D+4}\left(1+\int_0^1 (r+l)^{-2p-2\gamma_{p'}}r^{D-1}\,dr\right).
$$
The parenthesis has order at most $1,\log(1/l)$ or $l^{D-2p-2\gamma_{p'}}$ according as $2p+2\gamma_{p'}$ is less than, equal to or greater than $D$. For regular $p'$ all three become $o(1)$ after dividing by $l^{D/2-2p}$, since $D/2>2\gamma_{p'}$. For critical $p'$ the extra factor $\sqrt{\log(1/l)}$ in its scale makes the normalized bound vanish.

All normalized envelopes now have vanishing suprema. Therefore the same characteristic-function proof of LP-PHASE §5 applies to the **whole** vector, using (3) and the covariance limits just proved. This gives the Gaussian conclusion and block independence.

## 5. Fixed sample size and moments

For the normalized adjoined statistics the moment proof of RARE-LP §5, through its inequality (5), applies in both models: it uses only the add-one bounds (3) and the bounded envelope square integral and supremum, not the rare tilt. It gives uniform bounds at every fixed moment order with ordinary centering. Because capture has probability bounded away from zero in both regimes, conditional means and all joint moments can then be obtained by uniform integrability once joint convergence with the capture indicator is known.

Use an iid sequence and an independent $N\sim\operatorname{Poisson}(n)$ as in LP-PHASE §8. For any normalized coordinate the squared insertion has expectation $O(1/n)$; the expected absolute product of two different insertions is $O(J^2)$ by conditioning on the two locations and (3), where
$$
 J=\int w_p(x)e^{-cU_x}g(x)\,dx.
$$
By Cauchy–Schwarz, $nJ^2\le C\int e^{-cU_x}g(x)\,dx=O(a^2)$ from (3) and tube integration. Telescoping through the $|N-n|$ insertions gives expected squared difference $O(n^{-1/2}+a^2)$, up to an exponentially small term when $N$ lies outside $[n/2,2n]$. Thus the statistics transfer before conditioning. In the finite window the probability of differing observations in any fixed box about zero tends to zero, and capture is approximable by such boxes as in §3. In the many-patch regime capture holds with probability tending to one also for fixed sample size by the same simplex boxes. This proves joint transfer including capture, and completes the proof.

## Scope

These results concern fixed exponents, a strictly positive continuous sampling density, a normal approach to a fixed smooth positively curved boundary point, and **interior targets**. There is no claim of a quantitative rate, an exterior conditioning law, or an estimate uniform as the family of exponents varies. A targeted literature screen found no matching joint crossover result; this is not a priority certificate.
