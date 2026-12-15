# Rare absorption in a random convex hull: the anchor and the volume-biased cloud

Research manuscript. No point is adjoined to the sampled hull. This note is independent of the pinned surface-area drafts.

## 1. Theorem

Let $K\subset\mathbb R^d$, $d\ge2$, be a convex body. At one specified boundary point, written as $0$, assume only that the boundary is $C^2$ nearby with positive second fundamental form $B$ at that point. Take coordinates $(x',x_d)$ with inward unit normal $e_d$ and $D=d-1$ horizontal coordinates. Sample by a probability density which near $0$ is
$$
 f(x)=g(x)\operatorname{dist}(x,\partial K)^{\beta},\qquad
 \beta>-1,\qquad g(x)\longrightarrow g_0\in(0,\infty).
$$
Null sets are immaterial. Elsewhere the density is unrestricted. Use either $n$ independent draws or a Poisson process of intensity $nf(x)\,dx$. Denote the unordered cloud by $\eta_n$. Write
$$
 \alpha=\beta+1,\quad \gamma=D+2\alpha,\quad
 a=n^{-1/\gamma},\quad \delta=a^2\tau,\quad
 y_n=\delta e_d,\qquad 0<\tau=\tau_n\longrightarrow0 .
$$
There is no lower bound on the rate of decay of $\tau$. The event of interest is
$$
 E_n=\{y_n\in\operatorname{conv}\eta_n\}.
$$
For this absolutely continuous model interior membership is equivalent almost surely. At $\delta=0$ the event itself has probability zero. We analyze it from the inside.

Use scaled coordinates $x=(a u,a^2 z)$. For any cloud $\mathcal X$ in these coordinates define its projective hull and volume by
$$
 Z(\mathcal X)=\overline{\operatorname{conv}}\big(\{0\}\cup
      \{u/z:(u,z)\in\mathcal X\}\big),\qquad V(\mathcal X)=|Z(\mathcal X)|_D.
$$
The zero here lives in the **slope space** $\mathbb R^D$, not in the sampled hull. The base cloud $\mathcal X_n$ has the original Poisson law, or consists of $n-1$ independent observations in the fixed-size case. It always uses the scale $a$ defined by $n$. Let $\Pi$ have Poisson intensity
$$
 g_0 (z-B[u,u]/2)^\beta\,\mathbf1_{\{z>B[u,u]/2\}}\,du\,dz.
 \tag{1}
$$
Write $\mathrm B$ for Euler's beta function.

**Theorem.** For either model, as $n\to\infty$,
$$
 \mathbb P(E_n)\sim g_0\,\mathrm B(\alpha,D+1)\,
       \mathbb E[V(\Pi)]\,\tau^{D+\alpha}.
 \tag{2}
$$
The constant is positive and finite. In particular for continuous positive density at the contact ($\beta=0$), the exponent is $d$, not the exponent $(d+1)/2$ of the expected count in the near cap.

The **whole sample conditioned on absorption** admits the following approximation in total variation:

1. Draw the base cloud $\mathcal X_n$ biased by $V(\mathcal X_n)/\mathbb E V(\mathcal X_n)$.
2. Given this cloud draw $v$ uniformly from $Z(\mathcal X_n)$ and independently draw $t\sim\operatorname{Beta}(\alpha,D+1)$.
3. Add the one anchor with scaled coordinates
$$
           (u_*,z_*)=(-\tau(1-t)v,\ \tau t).
 \tag{3}
$$
Return the unordered cloud, mapping back to physical space if desired. No rejection step is needed for the approximation: it is a law on ambient configurations, and its probability of producing a point outside $K$ tends to zero.

Quantitatively, for small $\tau$ and large $n$ put
$$
 \varepsilon_{n,\tau}
 =\omega_g(C\sqrt\delta)+\tau^{\min(1,\alpha)}\log(e/\tau)+e^{-cn},
 \qquad
 \omega_g(r)=\operatorname*{ess\,sup}_{x\in K,\ |x|\le r}|g(x)-g_0|.
$$
The total variation error is $O(\varepsilon_{n,\tau})$, and
$$
 \mathbb P(E_n)=\tau^{D+\alpha}
 \left(g_0\,\mathrm B(\alpha,D+1)\,\mathbb E V(\mathcal X_n)
       +O(\varepsilon_{n,\tau})\right).
 \tag{4}
$$
Constants may depend on the fixed model. Formula (4) retains the finite-sample slope volume; its replacement by the limiting constant in (2) is not included in this error estimate.

With conditional probability $1-O(\tau^\alpha)$ there is exactly one observation of scaled depth at most $2\tau$. Delete it and record its $(t,v)$ by inverting (3); use a cemetery state on failure. The same total variation comparison holds for this **marked** description against steps 1–2. In any fixed bounded chart box, the conditional law of the remaining process restricted to the box, its **entire** projective hull, and the marks converges in total variation to the prescription with $\Pi$ in place of $\mathcal X_n$.

## 2. Estimates for the base process

Write the contact graph as $x_d=\phi(x')$ with $\phi(0)=0,\nabla\phi(0)=0$ and Hessian $B$. Convexity and positive local curvature make the supporting plane touch only at zero: any other contact would put an initial straight segment in the contact. By compactness,
$$
 z\ge c|u|^2\quad\text{on the entire scaled body}.
 \tag{5}
$$
In the physical cap of height $h$ near zero, vertical distance to the graph and distance to $\partial K$ agree up to a factor $1+O(h)$, uniformly. Indeed the nearest boundary point is within vertical distance at most $h$ and the graph has slope $O(\sqrt h)$ throughout the relevant neighborhood by (5). Use the elementary distance bounds for a Lipschitz graph with this slope. Integrating the vertical excess to power $\beta$ over a cap gives, for bounded small $s$,
$$
 n\,\mathbb P_f(x_d\le a^2 s)\le C s^{D/2+\alpha}=C s^{\gamma/2}.
 \tag{6}
$$
Here $\mathbb P_f$ is the single-point law. This follows from horizontal radius $O(a\sqrt s)$ and vertical integral $O((a^2s)^\alpha)$.

Let $\zeta=\min_{\mathcal X_n}z$ and $T=\max_{\mathcal X_n}|u|/z$, with $\zeta=\infty,T=0$ for the empty input. By (5)–(6),
$$
 T\le C\zeta^{-1/2},\quad
 \mathbb P(\zeta\le s)\le C s^{\gamma/2},\quad
 \mathbb P(T>R)\le C R^{-\gamma}\quad(R\ge1).
 \tag{7}
$$
Enlarge constants for bounded $R$. In particular $T^D$ has a uniformly bounded moment strictly greater than one. Except with probability $Ce^{-cn}$, zero lies in the interior of the convex hull of the slopes **without** adjoining slope zero. To see this choose fixed disjoint positive-mass balls in the physical body near the contact whose horizontal projections surround zero for every selection of representatives. Multiplication of each projected vector by an arbitrary positive factor preserves this surrounding property. Failure to hit a ball is exponentially unlikely.

## 3. Exact one-anchor formula

Let $N$ count original observations in $z\le2\tau$. By the second factorial moment and (6),
$$
 \mathbb P(N\ge2)\le C\tau^{D+2\alpha}.
 \tag{8}
$$
On $E_n$ there must be an observation strictly below $\tau$ almost surely. If $N=1$, denote that unique observation by $(u_*,z_*)$ and all the others by $\mathcal X$. They have depths $z>2\tau$. Then
$$
 E_n\quad\Longleftrightarrow\quad
 z_*<\tau\ \text{ and }\ v=-u_*/(\tau-z_*)\ \in\
 Y_\tau(\mathcal X):=\operatorname{conv}\{u/(z-\tau):(u,z)\in\mathcal X\}.
 \tag{9}
$$
Take the empty convex hull as empty. In a convex combination giving $(0,\tau)$, the total positive vertical displacement balances the unique negative displacement. Dividing the horizontal balance by this common number gives (9) with weights proportional to the far-point barycentric weights times $z-\tau$. Conversely divide the weights in (9) by the respective positive vertical distances, give the anchor weight $1/(\tau-z_*)$, and renormalize.

Let $\rho_n(u,z)=n a^{D+2} f(a u,a^2 z)$, zero off the scaled body. In the Poisson case integrate over the possible unique anchor by the one-point Poisson formula, equivalently by conditioning on the total count. For fixed size sum over the $n$ possible labels. In either case the remaining process has the base law inside the integral. Under (3) the absolute Jacobian is $\tau^{D+1}(1-t)^D$. Thus the joint measure of the deleted configuration and marks on $E_n\cap\{N=1\}$, **divided by $\tau^{D+\alpha}$**, has density relative to the unconditioned base law times $dt\,dv$ for $0<t<1$ equal to
$$
 \mathbf1_{\{\zeta>2\tau\}}\mathbf1_{\{v\in Y_\tau\}}
 (1-t)^D\, \tau^{-\beta}
       \rho_n(-\tau(1-t)v,\tau t).
 \tag{10}
$$
This identity is exact in both models. The exclusion of a second point at depth at most $2\tau$, not just $\tau$, keeps denominators in (9) away from zero relative to $z$.

## 4. Approximation of the density

We show that (10) differs in $L^1$ by $O(\varepsilon_{n,\tau})$ from
$$
    g_0\,\mathbf1_{\{v\in Z(\mathcal X_n)\}}\ t^\beta(1-t)^D .
 \tag{11}
$$

First approximate the spatial factors. On $\zeta>2\tau$, $Y_\tau$ lies in the ball of radius $2T$. If the original slopes surround zero, then
$$
 Z(\mathcal X_n)\subseteq Y_\tau
 \subseteq (1-\tau/\zeta)^{-1}Z(\mathcal X_n).
$$
Indeed each nonzero slope is multiplied by a factor in $[1,(1-\tau/\zeta)^{-1}]$ and the resulting hull still contains zero. The expected volume of the symmetric difference on this event is at most $C\mathbb E[T^D\min(1,\tau/\zeta)]$. The same bound up to constants pays for omitting $Z$ when $\zeta\le2\tau$. Failure of the surrounding event costs $O(e^{-cn})$ by Hölder and (7). Dyadic decomposition at $\zeta=\tau,2\tau,4\tau,\ldots$ up to one, with a geometric sum below $\tau$, gives
$$
 \mathbb E[T^D\min(1,\tau/\zeta)]
 \le C\tau^{\min(1,\alpha)}\log(e/\tau).
 \tag{12}
$$
Indeed on a depth shell of scale $s\le1$ the truncated $D$th radius moment is $O(s^\alpha)$ by (7). The portion $\zeta>1$ costs $O(\tau)$.

Next we bound the integrated mark-density error, allowing even $\beta<0$. Define $j_\beta(x)=x^\beta$ for $x>0$ and zero otherwise. For fixed $v$ put
$$
 b(t)=\frac{\phi(-a\tau(1-t)v)}{a^2\tau}.
$$
Use $b=\infty$ off a small graph ball, and $j_\beta(t-\infty)=0$. The graph ball may be chosen fixed and centered at zero; any admissible cap point lies in it for small $\delta$ by (5). Convexity of the local lower graph and its minimum at zero make $b(t)$ nonincreasing. The density factor in (10) is therefore
$$
 \tau^{-\beta}\rho_n(-\tau(1-t)v,\tau t)
 =\big[g_0+O(\omega_g(C\sqrt\delta)+\delta)\big]\, j_\beta(t-b(t))
 \tag{13}
$$
almost everywhere, by $na^{D+2+2\beta}=1$ and the cap distance comparison. In particular
$\int_0^1 j_\beta(t-b(t))\,dt\le1/\alpha$: on its positive range the argument increases with derivative at least one and lies in $(0,1]$.

For $m=\min(1,\alpha)$ one has
$$
 \int_0^1 |j_\beta(t-b(t))-t^\beta|\,dt
       \le C\min(1,\tau|v|^2)^m .
 \tag{14}
$$
When $\tau|v|^2$ is bounded away from zero the preceding integral bound suffices. Otherwise the graph applies throughout and $0\le b(t)\le L=C\tau|v|^2<1$. For $\beta\ge0$ compare to the translated function $j_\beta(t-L)$: the integral loss is at most $[1-(1-L)^\alpha]/\alpha=O(L)$ for small $L$. For $-1<\beta<0$ the first function dominates $t^\beta$ wherever positive, and the missing initial part costs at most $L^\alpha/\alpha$. The positive excess cannot exceed this loss because its total integral is at most $1/\alpha$. This proves (14).

Integrate (13)–(14) on $Y_\tau$, bounded by the ball of radius $2T$, before replacing that set by $Z$. By (7),
$$
 \mathbb E\left[T^D\min(1,\tau T^2)^m\right]
 \le C\tau^m\log(e/\tau).
$$
For example, on $T\asymp R\ge1$ use the bound $CR^{-2\alpha}\min(1,\tau R^2)^m$ and sum over dyadic $R$. Together with (12) this proves the claimed $L^1$ comparison.

## 5. Limiting cloud, constant, and normalization

On every bounded chart box, $\rho_n$ converges in $L^1$ to the density in (1). Indeed the rescaled lower graph converges uniformly there to $B[u,u]/2$ and $g$ tends uniformly in essential supremum to $g_0$. The graph-distance factor is $1+o(1)$ on that box; translation of $j_\beta$ is continuous in $L^1$ on bounded intervals since $\beta>-1$. Thus the finite-box processes converge in total variation by coupling common Poisson intensity and the two remainders. For iid input of size $n-1$ first compare the count in the box, binomial with success probability $O(1/n)$, to its matching Poisson count; given the count the locations are iid with the same law. This comparison follows also by coupling each Bernoulli trial with a Poisson variable of its mean, with error $O(n^{-2})$ per trial. The factor $(n-1)/n$ in intensity is negligible.

The image of (1) under $(u,z)\mapsto v=u/z$ has density
$$
 g_0\,\mathrm B(D+\alpha,\alpha)
       \left(\frac{2}{B[v,v]}\right)^{D+\alpha}
 \quad (v\ne0).
 \tag{15}
$$
Indeed set $u=zv$ and integrate $z^{D+\beta}(1-z B[v,v]/2)^\beta$ over $0<z<2/B[v,v]$. Under $v\mapsto B^{1/2}v$ this becomes the familiar isotropic intensity $c|v|^{-(D+\gamma)}$ with
$$
 c=g_0\,2^{D+\alpha}\mathrm B(D+\alpha,\alpha)/\sqrt{\det B}.
$$
Its convex hull contains zero in its interior almost surely: each of finitely many narrow angular sectors about the vertices of a regular simplex has infinitely many points near zero. The maximal radius has tail $O(R^{-\gamma})$, so the hull has finite positive expected volume. If a numerical expression is desired,
$$
 \mathbb E V(\Pi)
 =(\det B)^{-1/2}\,
       \mathbb E\,|\operatorname{conv}\Pi_{D,\gamma}(c\,\omega_{D+\gamma})|_D
$$
where $\omega_s=2\pi^{s/2}/\Gamma(s/2)$. The extra $\omega_{D+\gamma}$ converts the intensity to [their convention (2.4)](https://arxiv.org/pdf/1801.08008#page=4) in [Kabluchko, Marynych, Temesvari and Thäle, Corollary 2.15](https://arxiv.org/pdf/1801.08008#page=11), which gives the gamma-function evaluation for $\gamma>1$. That volume formula is prior work.

The local couplings can include the **entire** slope hull. Fix small $\epsilon>0$. All points with slope norm at least $\epsilon$ lie in the fixed box $|u|\le C/\epsilon,\ z\le C/\epsilon^2$ by (5), also for (1). With probability tending to one as $\epsilon\downarrow0$ the hull of these limiting slopes already contains $\epsilon B^D$, where $B^D$ is the Euclidean unit ball. This follows by taking a fixed finite selection of surrounding slopes of positive radii almost surely and then decreasing $\epsilon$. On that event agreement of the processes in the box gives exactly equal slope hulls. Enlarge the coupling box to include any requested bounded observation window. First $n\to\infty$ and then $\epsilon\downarrow0$ yield joint total variation convergence there. The volume moments of order slightly greater than one are uniformly bounded by (7) and its limiting counterpart. Hence expected volumes converge, and the same coupling, truncating the volume weights if necessary, works for the volume-biased laws with the marks. In particular $\mathbb E V(\mathcal X_n)$ is bounded away from zero for large $n$.

Integrating (11) gives $g_0\mathrm B(\alpha,D+1)\mathbb E V(\mathcal X_n)$. Integrate the $L^1$ comparison, use (8) divided by $\tau^{D+\alpha}$, and obtain (4) and then (2). Dividing the same comparison by the masses, bounded away from zero after this normalization, gives the marked total variation bound, with conditional cemetery probability $O(\tau^\alpha)$. Apply the measurable insertion map (3) to obtain the unmarked statement; on the cemetery event an arbitrary return costs at most its probability. This completes the proof.

## Boundaries and credits

The usual positive-height local limit for a ball is already contained in the radial defect process convergence of [Calka, Schreiber and Yukich, Theorem 4.1](https://arxiv.org/pdf/0912.4339#page=22). [Hayakawa et al.](https://link.springer.com/article/10.1007/s00440-022-01186-1) give general half-space-depth bounds for point absorption rather than this sharp rare-event equivalent and conditional law. The existence, geometry and moments of power-law Poisson hulls, including their role as projective limits, also have substantial prior literature, in particular [Kabluchko et al.](https://arxiv.org/abs/1801.08008) and [Kabluchko, Thäle and Zaporozhets](https://arxiv.org/abs/1805.01338). The proposed content is the moving target of vanishing **scaled** depth at arbitrary relative rates, the sharp absorption equivalent, and the conditional whole-cloud approximation with one anchor and the **volume bias** of the remaining sample. A usual weak local limit does not on its own justify conditioning on such a vanishing event. A targeted source screen, including recent work on absorption and random polytopes, is not a priority certificate.
