# The conditional surface-area law in the rare absorption layer

This companion uses the [pinned phase theorem](LP-PHASE.md) and [rare-absorption law](RARE-ABSORPTION.md), including their localization estimates. No point is added to the conditioned hull.

## 1. Statement

Use the globally $C^2$, positive-curvature body of LP-PHASE, a fixed contact $0\in\partial K$ and continuous strictly positive probability density $g$ on $K$. Write $d=D+1\ge2$, $a=n^{-1/(D+2)}$. In inward coordinates at zero take
$$
 y_n=(0,a^2\tau),\qquad \tau>0,\qquad \tau\to0
$$
at any rate. Use a Poisson process $\eta_n$ of intensity $ng\,dx$ or $n$ iid observations, and **condition** on $E_n=\{y_n\in\operatorname{conv}\eta_n\}$. This is the $\beta=0$ case of RARE-ABSORPTION. For $p\in[0,1]$ put
$$
 A_{p,n}=\sum_{F\ {\rm facet\ of}\ \operatorname{conv}\eta_n}
   |F|_D\,\operatorname{dist}(y_n,\operatorname{aff}F)^{1-p}.
$$
The conditioned hull is full-dimensional and contains $y_n$ in its interior almost surely. Write $q_p=1-p$, $\gamma_p=p$ for $p<1$ and $\gamma_1=0$. Use the scales of LP-PHASE:
$$
 s_p=\begin{cases}
 a^{D/2+2}, & 4\gamma_p<D\quad\text{(regular)},\\
 a^{D/2+2}\sqrt{\log(1/a)},&4\gamma_p=D\quad\text{(critical)},\\
 a^{D+2q_p},&4\gamma_p>D\quad\text{(singular)} .
 \end{cases}
$$

In the scaled chart at zero let $\Pi$ have constant Poisson density $g(0)$ on $\mathcal D=\{(u,z):z\ge B_0[u,u]/2\}$, with $B_0$ the positive second fundamental form. Let
$$
 Z=\overline{\operatorname{conv}}\big(\{0\}\cup\{u/z:(u,z)\in\Pi\}\big),
 \qquad V=|Z|_D,\qquad
 d\mathbb P^\star=(V/\mathbb E V)\,d\mathbb P .
$$
On this same input define $X_p$ for singular $p$ by LP-PHASE (18): pin zero to $\Pi$, sum $|T|_D(-b)^{q_p}\chi(w/R)$ for lower facets $z=b+w\cdot u$ with projected base $T$, subtract its **ordinary** expectation, and take $R\to\infty$ in ordinary $L^2$. The resulting random variables are defined under $\mathbb P^\star$ as well.

**Theorem.** For any fixed finite list of distinct $p$, conditional on $E_n$,
$$
 \left(\frac{A_{p,n}-\mathbb E[A_{p,n}\mid E_n]}{s_p}\right)_p
$$
converges jointly in law and in all fixed joint moments. The regular and critical limits are exactly the mutually independent Gaussian blocks of LP-PHASE (10) and (12). They are independent of the singular block, whose law is
$$
             (X_p-\mathbb E^\star X_p)_p
               \quad\text{under }\mathbb P^\star .
$$
The limiting covariance is positive definite; every singular marginal is non-Gaussian. The convergence in law can include the local remaining cloud and anchor marks of RARE-ABSORPTION. Their limiting law uses the **same** volume tilt, independently of the Gaussian blocks: conditional on $\Pi$ draw a uniform $v\in Z$ and, independently, $t\sim\operatorname{Beta}(1,D+1)$. The anchor itself does not enter the singular limit except through the pin.

This is a rare selection statement, not a claim that simply adjoining the target point to an unconditional sample gives the conditional law. In particular, the tilt must be carried through with the same local process as the singular statistics. Nor do we replace conditional means by the means computed at the original boundary point; a deterministic shift need not be negligible on these scales.

## 2. Moving a pin in the unconditioned reference problem

For any cloud $\mathcal X$ let $G_{p,c}(\mathcal X)$ be the same facet functional relative to $c$ after adjoining $c$ to $\mathcal X$, using $0^0=1$ and value zero for deficient hulls. On $E_n$, $G_{p,y_n}(\eta_n)=A_{p,n}$. Let $\mathcal X_n$ be the base sample of RARE-ABSORPTION, of Poisson intensity $ng$ or iid size $n-1$. Suppress the subscript $p$ on $G$ in this section.

Use $x=y-a^2s\nu_y$ in a fixed boundary tube, $r=|y|$ there and $r=1$ outside, $U_x=(\operatorname{dist}(x,\partial K)/a^2)^{(D+2)/2}$. Put
$$
 w_p(x)=a^{D+2}(r+a)^{-2\gamma_p}/s_p.
$$
For any fixed $k\ge1$ and $c=0$ or $y_n$,
$$
 \|D_xG_c/s_p\|_k\le C_k w_p(x)e^{-c_k U_x},\quad
 \sup_x w_p(x)\le C,\qquad
 n\int_K w_p(x)^2 e^{-c' U_x}g(x)\,dx\le C_{c'}\quad(c'>0).
 \tag{1}
$$
These are LP-PHASE (7), (9) and their proof with the following minor modifications. In the local support expression replace $y$ by $y-c$ in $h,\tau_y$. On guard success at scale $R$, when $r\ge C_1aR$ the support remains comparable to $r^2$ since $|c|\le a^2$; for $r<C_1aR$ it is $O((aR)^2)$. The flux cancellations and all guard and enclosure estimates remain unchanged, keeping the deterministic point in the localization box if present. This works with either sample model and also a fixed number of extra points in general position (for almost every choice of those locations), as they can only help enclosure and cost a bounded addition to the local count. The same estimates hold for sample sizes $n-O(1)$.

We claim
$$
 \operatorname{Var}\big((G_{y_n}(\mathcal X_n)-G_0(\mathcal X_n))/s_p\big)
 \longrightarrow0.
 \tag{2}
$$
For the Poisson case bound the variance by the integrated squared insertion via LP-PHASE (8); for iid input the Efron–Stein inequality and replacement through a common sample of one fewer point give at most a fixed multiple of the corresponding integral. For regular $p$, in each fixed chart away from zero both pins escape all fixed guard boxes and the changes have the same limiting quadratic coefficient in LP-PHASE (6). Thus the difference of the increments divided by $a^{D+2}$ tends to zero in second moment at fixed $y\ne0,s$. Here one may take a fixed large guard scale before sending the scale to infinity using the uniform fourth moments. In iid input the same local coupling is available by the finite-box binomial-to-Poisson argument of RARE-ABSORPTION §5. The integrable domination is precisely that of LP-PHASE (9). For critical $p$ use the polar graph substitution $t=a^\xi$, $0<\xi<1$, of LP-PHASE §4 (here $t$ is graph radius, not the anchor mark). Since $|c|/t^2\to0$, after multiplication by $t^{2p}a^{-D-2}$ both increments again have the same local limit. The regions outside this substitution cost $O(1/\log(1/a))$ in the normalized square integral. This proves (2) in both cases.

For singular $p$ use the chart at zero. On any fixed bounded box of insertion locations $(u,z)$ the rescaled marginal intensities are bounded. For almost every such location, the two normalized increments have difference tending to zero in $L^2$. Indeed guards at zero of a large fixed scale $R\gg1+|u|+\sqrt z$ restrict both computations to $Q_{CR}$ by the horizontal margin and depth argument of LP-PHASE §2. In these coordinates the two pin positions are $(0,0)$ and $(0,\tau)$. A changed lower facet has support power times area, divided by $s_p$, equal to
$$
 |T|_D(\tau-b)^{q_p}(1+a^2|w|^2)^{p/2}
 \tag{3}
$$
for the moving pin, and the same with zero in place of $\tau$ for the fixed pin. In the common limiting finite box, the sample with the fixed pin and the insertion is almost surely in general position, so the lists of visible and new facets are stable under this perturbation. Horizontal degeneracies also have measure zero for almost every insertion. Contributions converge by continuity, including at zero support. Use (1) for uniform fourth moments and then enlarge the guard scale. Outside $Q_{CR}$, the square integral is $O(R^{D-4p})+O(e^{-cR^{D+2}})$ in the limit: the region $r\le aR,\ s\le R^2$ fits in that box and the remainder is bounded by (1) integrated over its complement in tube coordinates. This tends to zero since $4p>D$, proving (2).

## 3. The joint reference limit

Define
$$
 \mu_{p,n}=\mathbb E[G_{p,y_n}(\mathcal X_n)],\qquad
 U_{p,n}=(G_{p,y_n}(\mathcal X_n)-\mu_{p,n})/s_p.
$$
With the ordinary base law the $U_{p,n}$ have the LP-PHASE limit, jointly with the local chart at zero and $Z(\mathcal X_n)$ of RARE-ABSORPTION. Here is the joint justification. By (2) one may use the fixed-pin centered statistics. The singular variables have the local $L^2$ approximations of LP-PHASE §6. The Gaussian characteristic functions there are asymptotically independent of **any bounded local test** in a fixed box: in the shared-process covariance identity its increment is bounded and zero outside the box, and the Gaussian-coordinate increment is $o(1)$ in first moment uniformly by LP-PHASE (14). Each fixed box has bounded mean count. The entire projective hull can be added by truncating the slopes near zero as in RARE-ABSORPTION §5, an approximation exact with arbitrarily high probability. This yields joint convergence, also with the volume and the conditional uniform mark on that hull (one can couple the local processes and slope hull exactly on success). Equivalently test the Gaussian characteristic functions against the bounded functions of those local approximations before removing the cutoffs. For iid size $n-1$ use the same prefix coupling and $L^2$ transfer as LP-PHASE §8; the chance that the $O(\sqrt n)$ expected differing observations change a fixed box is $O(n^{-1/2})$. Thus the same conclusion holds.

By RARE-ABSORPTION (7) the volume weights have a uniform moment greater than one, and their means converge to $\mathbb E V>0$. Truncating the weights therefore proves the claimed joint **distributional** convergence of the $U_{p,n}$ and marks under the finite volume-biased proposal, with the change of measure $V/\mathbb E V$ on the limit process.

## 4. Inserting the rare anchor

In the proposal the anchor is $Q=(u_*,z_*)=(-\tau(1-t)v,\tau t)$ in the scaled chart, where $0<t<1$. For any fixed $t,v$ this point belongs to the domain for all sufficiently large $n$, because the scaled lower graph at $u_*$ is $O(\tau^2|v|^2)$. Its physical location is in the cap at depth $a^2\tau$ when admissible. We claim
$$
 D_Q G_{p,y_n}(\mathcal X_n)/s_p\ \longrightarrow 0
 \quad\text{in probability under the marked proposal}.
 \tag{4}
$$
An inadmissible anchor may be assigned an arbitrary statistic on the exceptional event of vanishing probability.

First work at deterministic $t,v$ under the ordinary base law. For regular or critical $p$, (1) proves the assertion since $\sup w_p\to0$ in those regimes. For singular $p$, take the same fixed large guard scale at zero as in §2. The old visible lower facets satisfy $b+w\cdot u_*\ge z_*$ and new facets have equality. The pin forces $b\le\tau$. Thus
$$
 0\le \tau-b\le \tau-z_*+w\cdot u_*\le C_R\tau(1+|v|).
$$
By (3), each changed facet contributes $o(1)$ in the normalized coordinates. Their number is bounded in probability at fixed guard scale. Enlarging it proves the assertion at almost every fixed $t,v$. To integrate under the proposal, its density with respect to the base cloud times $dt\,dv$ is a bounded constant times $(1-t)^D\mathbf1_{\{v\in Z(\mathcal X_n)\}}$ by cancellation of the volume bias against uniform sampling. Restrict to bounded $v$ and use dominated convergence. The rest costs at most a constant times $\mathbb E[T_n^D\mathbf1_{\{T_n>L\}}]$ for a cutoff $L$, where $T_n$ is the maximal slope norm and has uniformly integrable $D$th power. This proves (4).

The marked total variation conclusion of RARE-ABSORPTION now gives the conditional joint law with **reference** centers $\mu_{p,n}$. Reconstruct the cloud and adjoin the target only for the evaluation of the statistic: on $E_n$ it already belongs to the hull, so this step makes no change there. On the negligible cemetery event use any return when testing convergence in law. We next justify the mean replacement and all moment assertions; they do not follow from total variation alone.

## 5. Moment control under rare conditioning

First every fixed moment of $U_{p,n}$ is bounded under the unweighted base law. We give the argument since the rare conditioning requires more than second moments. Fix an even integer $m\ge2$ and put $F=U_{p,n}$. For the Poisson case apply LP-PHASE (8) to $F,F^{m-1}$, noting that for real numbers
$$
 |(x+h)^{m-1}-x^{m-1}|\le C_m |h|(|x|^{m-2}+|h|^{m-2}).
$$
With $W(x)=C_m w_p(x)e^{-c_m U_x}$, (1) bounds the $L^m$ norm of a difference by $W(x)$ and gives $\sup W\le C_m,\ n\int W^2 g\le C_m$. Hölder's inequality, with exponents $m,m,m/(m-2)$ in the first product when $m>2$, yields
$$
 \|F\|_m^m\le C_m(1+\|F\|_m^{m-2}).
 \tag{5}
$$
All finite-$n$ moments exist by the global polynomial bounds.

For independent samples use the product-space covariance identity obtained by sharing the inputs one at a time. At step $i$, let the two samples have identical first $i-1$ inputs, independent later ones, and let the $i$th slot in both be evaluated at $x$ and then at an independent $x'$ with common density $g$. Half the expected product of these two differences for $F,F^{m-1}$ equals the change in their expected product upon sharing slot $i$; this follows by expansion. Summing gives their covariance. Conditional on $x,x'$, each difference of $F$ has $L^m$ norm at most $W(x)+W(x')$ by removing slot $i$ and using (1). Each value of $F$ with that slot fixed has norm at most $\|F\|_m+C_m$, by comparison with a fresh random slot and the same bound. Hölder as above, followed by integration in $x,x'$ and summation, gives (5), since $n\iint(W(x)+W(x'))^2g(x)g(x')\,dx\,dx'\le C_m$. Thus all these moments are uniformly bounded.

It follows also that the normalized statistic with the same reference center has bounded moments on adding one or two deterministic points anywhere in $K$, for almost every choice, by (1). This remains true with an iid base of size $n-2$ by comparison with size $n-1$ using one fresh observation.

Now use the exact marked density (10) of RARE-ABSORPTION for $\beta=0$. Its indicator of allowed slopes implies $|v|\le 2T_n$, and the spatial density factor is bounded. For the $k$th absolute moment of the normalized statistic with reference center, on the unique-anchor part of $E_n$, divide by $\mathbb P(E_n)\asymp\tau^{D+1}$. The resulting integral is bounded by
$$
 C_k\int_0^1\int_{\mathbb R^D}
         \mathbb P(T_n\ge |v|/2)^{1-1/l}\,dv\,dt
$$
by Hölder with $l>1$ and the uniform $kl$th moment for a deterministic inserted location (ignore inadmissible locations). This is bounded by RARE-ABSORPTION (7) when $(D+2)(1-1/l)>D$.

For the part with at least two observations at $z\le2\tau$, bound the nonnegative integrand by summing over ordered pairs of these observations without imposing $E_n$; evaluate with the target adjoined so the statistic is defined off $E_n$. The two-point Poisson formula or the iid pair sum, and the moment bound with two deterministic extras, give $O_k(\tau^{D+2})$ before dividing by $\mathbb P(E_n)$, by the cap estimate. Thus the exceptional event contributes $O_k(\tau)$, despite the possibly very small absorption probability.

We have uniform bounds at every fixed moment order under the actual conditional law. The joint convergence of §4 therefore gives convergence of all fixed joint moments, in particular of the first moments needed to subtract the conditional means. The limit has positive definite covariance because $0<V<\infty$ almost surely and hence volume bias is an equivalent change of measure. A nontrivial affine relation after bias would already hold before bias, contrary to LP-PHASE.

## 6. Why the singular limit is still non-Gaussian

Equivalence of measures alone would not establish this. Pass to the standard paraboloid by LP-PHASE (19); the deterministic change of coordinates on slopes only multiplies their volume by a positive constant, which cancels from the tilt. When $D=1$ and $q_p\le1/4$, the one-sided essential bound in LP-PHASE §7 survives any equivalent change of measure, and the tilted variance is positive. For all other singular marginals use the two-copy local perturbation of that section at horizontal distance $L$. It has probability at least $\exp(-CL^{D+2})$ and forces a coupled difference of magnitude at least $cL^{D+2q_p}$.

One can additionally force both slope volumes to exceed a fixed positive constant: in the common input require one or more points in each of finitely many fixed bounded open boxes strictly above the standard parabola whose slopes surround a fixed ball. This event has fixed positive probability and is independent of the translated wall and apex constraints for all large $L$. Indeed in the translated coordinates of LP-PHASE §7 each fixed bounded box has $Z$-coordinate tending uniformly to $1/2$, outside the constrained cap $Z\le 2b_0<1/4$. Here $Z$ denotes the translated vertical coordinate only. Therefore under the original two-copy coupling at least one of the two marginals must have a large deviation **with its volume bounded below**. For any fixed center $m_0$, by the union bound,
$$
 \mathbb P^\star(|X_p-m_0|\ge c' L^{D+2q_p})
   \ \ge\ c''\exp(-C'L^{D+2}).
$$
Since $2(D+2q_p)>D+2$ in the remaining cases, this is impossible for a Gaussian. Subtracting the tilted mean does not alter this conclusion.

## Scope

The conditional law here assumes $\tau\to0$ from above and a strictly positive continuous density. RARE-ABSORPTION allows a broader power law for the density, but that extension is **not** asserted for these statistics. Containment has probability zero for an exterior point or an exactly tangent point under the continuous volume law. The inputs to this corollary are the rare-event disintegration and the pinned phase theorem; it should not be counted as an independent second proof of either. A targeted search did not locate this exact conditional theorem, but is not a priority certificate.
