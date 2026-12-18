# Sharp minimax duration powers in planar tug-of-war wedges

In the original planar noisy DeBlassie–Smits game (\(1<p<\infty\)) and their separate fixed-length noiseless game (\(p=\infty\)), let \(\tau\) be the number of turns until termination in the wedge \(W_\eta\), \(0<\eta<2\pi\). Strategies below are deterministic Borel strategies on the corresponding original histories. Fix any positive step size. For each sufficiently deep axial start define
\[
 V_-(t)=\sup_{\mathrm I}\inf_{\mathrm{II}}\Pr(\tau>t),\qquad
 V_+(t)=\inf_{\mathrm{II}}\sup_{\mathrm I}\Pr(\tau>t).
\]
Then
\[
 \lim_{t\to\infty}\frac{\log V_-(t)}{\log t}
 =\lim_{t\to\infty}\frac{\log V_+(t)}{\log t}
 =-\frac{\lambda_p(\eta)}2.
 \tag{1}
\]
For finite \(p\), \(\lambda_p(\eta)\) is the unique \(\lambda>\max(0,(p-2)/(p-1))\) satisfying
\[
 \eta=\pi\left[1+
 \frac{(p-1)(1-\lambda)}
 {\sqrt{(p-1)\lambda((p-1)\lambda-(p-2))}}\right].
 \tag{2}
\]
For \(p=\infty\),
\[
 \lambda_\infty(\eta)=
 \begin{cases}
 [\,2\eta/\pi-(\eta/\pi)^2\,]^{-1},&0<\eta<\pi,\\
 1,&\pi\le\eta<2\pi .
 \end{cases}
 \tag{3}
\]
Consequently, for every \(s<\lambda_p(\eta)/2\), \(s>0\), Player II has a strategy making \(\sup_{\mathrm I}\mathbb E\tau^s<\infty\) from every fixed start. For \(s>\lambda_p(\eta)/2\), from a deep axial start Player I has **one** strategy with infinite \(s\)-th moment against every Player II. No general equal-moment endpoint is claimed: [the separate finite-noise equality result](deblassie-smits-tug-of-war-noisy-critical-endpoint.md) concerns \(s=1\) only.

The two primary sources are [DeBlassie–Smits noisy, PTRF 155 (2013), 347–378, Theorems 1.1 and 1.3 and §2](https://link.springer.com/content/pdf/10.1007/s00440-011-0400-5.pdf#page=4) and [their fixed-length noiseless paper, SPA 123 (2013), 4219–4255, Theorems 1.2 and 1.4 and §2](https://www.sciencedirect.com/science/article/pii/S0304414913001816). They treat the first-moment threshold, not both optimal tail powers at a fixed positive mesh. Brownian cone-exit exponents and PDE \(p\)-harmonic sector exponents are known in their respective continuum models; these do not identify the adaptive discrete minimax tails. We use the one-step Taylor, radial crossing, cancellation and legal scale-selection estimates of [the sharp threshold manuscript](deblassie-smits-tug-of-war-sharp-wedge-angle.md), which treats \(\lambda=2\) as the first-moment threshold.

## 1. Sector profiles used here

Use the unscaled normalized operators \(L_p=\Delta+(p-2)\Delta_\infty\) for finite \(p\), \(L_\infty=\Delta_\infty\), where \(\Delta_\infty=\widehat{\nabla u}^{\,T}D^2u\widehat{\nabla u}\). The angular-slope integral (3) in the sharp threshold manuscript applies at every \(\lambda>\max(0,(p-2)/(p-1))\): its denominators are positive, the lower endpoint limit of the full angle is infinity, and the angle decreases continuously to zero with increasing degree. Thus it gives (2), and an even positive \(p\)-harmonic \(u=r^\lambda f(\theta)\) on the open sector, with \(f\) smoothly vanishing with nonzero derivative on each side and with \(|\nabla u|\asymp r^{\lambda-1}\) through the closed sector. These facts also follow from the classical sector construction, e.g. [Lundström–Singh, arXiv:2111.02721, Lemma 3.1](https://arxiv.org/abs/2111.02721). Only angles below \(2\pi\) are used as geometric wedges.

For the noiseless upper estimate at \(\eta<\pi\), use the corresponding infinity-harmonic profile of any larger sector strictly below \(\pi\), whose homogeneity \(\lambda>1\) is given by (3). To see the profile directly, in the polar Hessian formula of the main note set \(v=-f'/(\lambda f)\). On the positive-angle branch the equation \(\Delta_\infty(r^\lambda f)=0\) gives
\[
 \frac{d\theta}{dv}=\frac{v^2}{(1+v^2)(\lambda(1+v^2)-1)},\qquad
 f=\exp\!\left(-\lambda\int_0^\theta v(s)\,ds\right).
\]
The integral from zero to infinity is \(\frac{\pi}{2}(1-\sqrt{(\lambda-1)/\lambda})\), with partial fractions of numerators \(1,\ 1-\lambda\). The function decreases strictly on the positive-angle branch, is smooth off the axis until the first side, and is positive there. We explicitly avoid taking derivatives on its potentially nonsmooth axis. For the other noiseless estimates we will instead use a smooth auxiliary finite-\(P>2\) profile. For such a profile the main note's exact directional calculation says
\[
 \Delta_\infty(r^\lambda f)
 =\lambda(\lambda-1)r^{\lambda-2} f
           \frac{1+v^2}{1+(P-1)v^2}.
 \tag{4}
\]
Thus its sign agrees with \(\lambda-1\), and the sign is strict on every compact inner angle.

## 2. Shorter-duration player: a uniform tail upper bound

Scale so the mesh is one. Fix any \(0<\beta<\lambda_p(\eta)\). For finite \(p\) choose a larger reference sector \(W_{\eta'}\), \(\eta<\eta'<2\pi\), with sector exponent \(\lambda>\beta\), and put \(w=u^{\beta/\lambda}\) using its positive profile. On a closed angular sector strictly inside the reference one but containing the actual angular range, \(w>0\), \(w\asymp r^\beta\), and
\[
 |\nabla w|\asymp r^{\beta-1},\quad |D^j w|\lesssim r^{\beta-j}\ (j=2,3),
 \qquad L_p w\le-c r^{\beta-2},
\]
by the strictly concave power rule. Define also \(w_* = w^{\min(1,2/\beta)}\), of degree \(\beta_*=\min(\beta,2)\), with the same gradient direction and the corresponding strict negative bound of degree \(\beta_*-2\).

For the noiseless game with \(\eta\ge\pi\), choose \(\eta<\eta'<2\pi\) and finite \(P>2\) so large that \((P-2)/(P-1)>\beta\). The degree \(\lambda\) of its \(P\)-harmonic profile on \(W_{\eta'}\) is between \((P-2)/(P-1)\) and \(1\), since the angle at degree one is \(\pi\). Equation (4) gives strict negative \(\Delta_\infty u\) throughout the inner angular range. The same construction of the two concave powers then has the asserted estimates with \(L_\infty\).

For the noiseless game with \(\eta<\pi\), take \(\eta'<\pi\) slightly larger than \(\eta\) so that the infinity-harmonic degree \(\lambda\) of the reference profile is larger than \(\beta\). With a small fixed angular shift \(\delta>0\), use the glued function
\[
 w(r,\theta)=r^\beta f(|\theta|+\delta)^{\beta/\lambda},\qquad
 w_*=w^{\min(1,2/\beta)} .
\]
On the upper half use the smooth positive-angle representative \(r^\beta f(\theta+\delta)^{\beta/\lambda}\), and analogously with \(-\theta+\delta\) on the lower half, either at zero. Each selected smooth representative agrees with the glued function at the current point and is at least it in a small angular neighborhood, by the monotonicity of \(f\). Each representative has the asserted estimates on local neighborhoods avoiding its own shifted singular axis, by the infinity-harmonic equation and concave power chain rule. The same comparison holds for \(w_*\). This is the rotated smooth-branch idea used in the subcritical mean bound of the 2013 noiseless paper (§4), now on the homogeneous profiles of the desired degrees.

Evaluate these test functions at the translated point \(z=x+\ell e_1\), for a sufficiently large fixed \(\ell\). For every \(x\in W_\eta\), the absolute angle of \(z\) is at most that of \(x\) and \(|z|\ge m_\eta\ell>0\). Indeed, minimizing \(|x+\ell e_1|\) on each ray gives either \(\ell\) or \(\ell|\sin\theta|\), the latter only for angles with \(|\theta|>\pi/2\) and bounded away from \(\pi\). Thus even for a nonconvex actual wedge every legal one-step ball about \(z\) is away from the artificial vertex and lies within the fixed angular buffers, by large \(\ell\). In the glued case require its angular width to be smaller than \(\delta/2\).

Player II chooses the negative unit gradient of the relevant smooth representative on a win. Since the leading drift orders dominate the \(O(r^{\beta-3})\) and \(O(r^{\beta_*-3})\) one-step errors for all \(|z|\ge m_\eta\ell\), the gradient Taylor calculation of the main manuscript, with signs reversed, gives simultaneously nonpositive conditional drift for \(w\) and drift at most \(-c r^{\beta_*-2}\) for \(w_*\). The glued test satisfies the same bounds by its upper representative; the two representatives have parallel gradients at the center.

Stop at translated radius at least \(R\) or at termination, whichever is first, except that in the noisy model stop at the boundary strip entrance (one turn before forced termination). Any last step needed for a test value is the full proposed displacement, even if a literal noiseless boundary crossing stops the move earlier; it remains in the angular buffer and does not alter the stopping time. The stopped tests are nonnegative at these landing locations. The supermartingale \(w\) bounds the probability of a radial stop by \(C(x_0)R^{-\beta}\). Before the truncated stop \(\sigma_R\), the uniform negative drift of \(w_*\) is at least \(cR^{\beta_*-2}\) in magnitude. Optional stopping first at \(n\wedge\sigma_R\) gives
\[
 \mathbb E_y\sigma_R\le C R^2
\]
from *any* inside state with \(|y+\ell e_1|<R\) and any past history, since \(w_*(y+\ell e_1)\lesssim R^{\beta_*}\). By the Markov bound and successive conditional blocks of \(O(R^2)\) turns, \(\Pr(\sigma_R>t)\le C e^{-c t/R^2}\). Hence the same fixed Player II strategy, against every opponent, gives
\[
 \Pr_{x_0}(\tau>t)\le C(x_0) R^{-\beta}+C e^{-c(t-1)/R^2}.
 \tag{5}
\]
With \(R\) of order \(\sqrt{t/(K\log t)}\) for large fixed \(K\), this is \(O_{x_0}(t^{-\beta/2}(\log t)^{\beta/2})\). The upper claim in (1) follows on letting \(\beta\uparrow\lambda_p(\eta)\). For \(s<\lambda_p(\eta)/2\) choose \(\beta>2s\) for the asserted moment bound by tail integration.

## 3. Longer-duration player: a uniform lower bound and one infinite-moment policy

For any \(\beta>\lambda_p(\eta)\) use an inner angle with a smooth reference degree \(\lambda<\beta\). For finite \(p\) choose it by (2), using the game parameter itself. For the noiseless game choose \(1<\lambda<\beta\) above \(\lambda_\infty(\eta)\) (arbitrarily close to it), and finite \(P>2\) sufficiently large: by (2) in the limit \(P\to\infty\) the angle is below \(\eta\), including when \(\eta\ge\pi\). Equation (4) gives positive \(\Delta_\infty u\). In either case raise \(u\) to the power \(\beta/\lambda>1\) and use the strictly subharmonic, slightly lowered angular buffer of the main manuscript, i.e. subtract \(\delta r^\beta\) from this power. The proof of the strict drift and radial crossing there does not use \(\beta<2\): the power rule has the same positive sign, the angular level \(f^{\beta/\lambda}\ge\delta/2\) keeps the derivative bounds uniform, and the one-step error is \(O(r^{\beta-3})\) against a favorable drift of order \(r^{\beta-2}\). The inner cone is a fixed angular distance from the actual sides. Thus from a sufficiently deep start near its axis the same stopped-submartingale inequality gives radial success, or indefinite survival in the gradient phase, with probability at least \(cR^{-\beta}\). On finite radial success the cancellation strategy gives at least a fixed conditional probability of a further \(c'R^2\) turns. This constructs a deterministic strategy, depending on the chosen large \(R\), with
\[
 \inf_{\mathrm{II}}\Pr(\tau>c'R^2)\ge c''R^{-\beta}.
 \tag{6}
\]

The deep start in (1) can be fixed independently of the chosen \(\beta\), even though the radius needed for its barrier may depend on \(\beta\). In the noiseless game use a finite prefix of axial unit moves on I wins; conditional on a long enough all-I prefix it reaches the desired axial region. In the noisy game prescribe \(e_1\) on I wins through a chosen deterministic length. Conditional on an all-I prefix, its virtual positions are \(x_0+n e_1+\sum_{j\le n}Z_j\), with independent bounded centered noise vectors. From a sufficiently deep initial axial \(x_0=Le_1\), with probability at least \(3/4\) this virtual path stays in a fixed safe true angular sector and beyond the forced ending strip until the end of the prefix: by the bounded-increment Hoeffding bound, the probability that \(\left|\sum_{j\le n}Z_j\right|>c_0(L+n)\) at some \(n\ge1\) is at most
\[
 C\sum_{n\ge1}\exp(-c(L+n)^2/n)\le C'e^{-2cL},
\]
where \(c_0>0\) is a small fixed choice for the true wedge. Also at the last step its angle tends to zero in probability and its radius tends to infinity as the chosen prefix length grows, by the law of large numbers. For each desired barrier fix a long enough length, and switch to it if the observed position is in its usable deep angular neighborhood (otherwise choose any strategy). The all-I and safe favorable-noise prefix has a fixed positive probability regardless of the opponent, and the usable starting values can be uniformly bounded below by the barrier's positive threshold by this choice of prefix. This steering argument also works uniformly over an initial ball of radius \(3\alpha\) around the same \(x_0\). No observation of the actual coin outcomes is required by the noisy policy.

Set \(R\) of order \(\sqrt t\) suitably large in (6) after this prefix. This gives the lower claim in (1) by letting \(\beta\downarrow\lambda_p(\eta)\). It is a scale-dependent policy for (1), as is allowed in the minimax survival probability. For the distinct infinite-moment conclusion take \(\lambda_p(\eta)<\beta<2s\). At a chosen scale \(R\), (6) and the prefix give a conditional lower bound \(cR^{2s-\beta}\) for the \(s\)-th moment, tending to infinity. Use the legal deterministic scale choice of Section 5 in the main manuscript: in the noisy game the initial zero-vector stage has \(\mu_0=\delta_0\), and in the fixed-length noiseless game alternate full opposite moves on the observed leading I wins. In both models the count \(N\) has tail at least \(2^{-n}\), the selection position is in the fixed start neighborhood, and one chooses \(R_N\) with moment bound at least \(4^N\). Nonselection of positive probability already gives \(\tau=\infty\); otherwise the conditional moment lower bounds imply \(\mathbb E\tau^s\ge\mathbb E4^N=\infty\). This last step is a single strategy independent of the opponent, rather than a conclusion from unbounded optimized moments alone.

**Provenance.** Sector exponents and smooth/rotated barrier ideas have the individual antecedents noted above. The 2010/2013 DeBlassie–Smits papers discuss tail exponents for ordinary Brownian motion, not the fixed-step adaptive game, and their lower-angle stochastic result is a first-moment bound. Targeted searches for tug-of-war wedge duration exponents and higher exit moments did not locate the two-sided minimax comparison or this strict all-moment characterization. The arguments prove the power limits, not a constant-factor equivalent at the exact exponent.
