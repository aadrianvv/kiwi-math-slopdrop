# An every-point normalized trace for positive harmonic functions, and the square-Dini Hopf criterion

**New scope.** In any bounded nontangentially accessible (NTA) domain \(D\subset\mathbb R^n\), \(n\ge2\), divide a positive harmonic function \(u\) by the Green function \(g=G_D(o,\cdot)\) with one interior pole. At **every** boundary point its nontangential quotient has an extended limit, equal to the integral of the Naïm kernel against the Martin representing measure of \(u\). This holds for arbitrary finite positive trace measures, including singular ones. We give an explicit criterion for the limit to be finite and a flat-domain example showing that an unbounded approach aperture cannot be allowed uniformly in the data.

**The older question.** [Maz’ya 2018 Problem 36, §5.15](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=20), asks whether the signed improper integral in (5.15), under the square-Dini requirement (5.14), is necessary and sufficient for positivity of the inner normal derivative at a boundary minimum. With homogeneous local Dirichlet data and **finite** derivative, it is: this is a consequence of the cited [Kozlov–Maz’ya 2005 asymptotics](https://users.mai.liu.se/vlama82/pdf/Lip.pdf#page=15), not a new asymptotic formula. The usual Hopf **lower-limit** inequality for arbitrary nonconstant harmonic \(u\) attaining a local minimum is instead equivalent to the truncated signed integrals being bounded above, not necessarily convergent. If a finite positive derivative is requested for all continuous nonnegative boundary traces, even the flat case fails. The every-point theorem gives a sharp trace criterion under the stated geometric integral condition.

## 1. Every-point trace theorem

Fix \(o\in D\). Write \(\mu=\omega^o\) for harmonic measure, \(K(x,\zeta)=d\omega^x/d\mu(\zeta)\) for its continuous Martin version, and \(\nu_u\) for the finite positive measure normalized by
\[
                        u(x)=\int_{\partial D}K(x,\zeta)\,\nu_u(d\zeta).
\]
For \(q\ne\zeta\) in \(\partial D\) write \(\Theta(q,\zeta)=\lim_{x\to q}K(x,\zeta)/g(x)\), the Naïm kernel with base point \(o\), and set \(\Theta(q,q)=+\infty\). Then
\[
        \lim_{x\to q\ {\rm nontangentially}}\frac{u(x)}{g(x)}
        =\int_{\partial D}\Theta(q,\zeta)\,\nu_u(d\zeta)               \tag{1}
\]
in \((0,\infty]\) if \(u\not\equiv0\). Nontangentially means in any fixed region \(d(x,\partial D)\ge a|x-q|\), \(a>0\), along points tending to \(q\). If \(a_r\) is an interior corkscrew at \(q\) and \(\Delta(q,r)=\partial D\cap B(q,r)\), then for sufficiently small \(r=|q-\zeta|>0\),
\[
 \Theta(q,\zeta)\asymp
   \frac{1}{g(a_r)\,\mu(\Delta(q,r))}
    \asymp \frac{r^{2-n}}{g(a_r)^2}.                                 \tag{2}
\]
In particular finiteness in (1) is equivalent to finiteness of the integral of the last weight near \(q\), with an atom at \(q\) counted as infinite. Away from \(q\), the kernel is bounded.

**Proof.** We use the local boundary Harnack and Carleson inequalities, local harmonic-measure doubling and the Green/harmonic-measure comparison, and the change-of-pole estimate of [Jerison–Kenig 1982, §4, especially Lemmas 4.8–4.11](https://doi.org/10.1016/0001-8708(82)90055-X). Their Lemma 4.11 is also stated explicitly in [Azzam–Mourgoglou–Tolsa 2017, Lemma 4.4](https://msp.org/apde/2017/10-3/apde-v10-n3-p02-s.pdf). Jerison–Kenig §5 gives the unique continuous Martin kernel, zero continuously on the boundary away from its pole, and the representing measure. Section 7 or the local boundary Harnack oscillation argument gives existence of the finite positive ratio limit defining \(\Theta(q,\zeta)\) for distinct points: both functions vanish near \(q\) and are harmonic there. In the oscillation argument subtract the current infimum and subtract from the current supremum times \(g\); on a fixed smaller ball at least one of the two ratios is bounded below by a uniform fraction of the previous oscillation, by comparison at a corkscrew, contracting the oscillation. The off-diagonal kernel itself and its continuity are classical; for a modern substantially more general continuity theorem see [Kajino–Murugan, Proposition 3.14](https://arxiv.org/pdf/2312.08546#page=76).

For \(s=|X-\zeta|\) small and \(d(X,\partial D)\ge b s\) with fixed \(b>0\), the change of pole and nondegeneracy give
\[
                         K(X,\zeta)\asymp 1/\mu(\Delta(\zeta,s)).    \tag{3}
\]
Indeed use the surface ball of radius \(s/4\) about \(\zeta\), so both \(X\) and \(o\) are outside its double. The two normalized harmonic measures on that ball are comparable by the change-of-pole estimate, so their Radon–Nikodym quotient is comparable to the ratio of their masses on the ball. That mass from \(X\) is bounded below by interior Harnack chains from an interior corkscrew of the ball and harmonic-measure nondegeneracy there; the chain length is bounded in terms of \(b\). Continuity and full support of \(\mu\) make the resulting inequalities valid at \(\zeta\) itself, and doubling replaces \(s/4\) by \(s\). Now compare the ratio at a corkscrew \(a_{\kappa r}\) about \(q\), where \(\kappa>0\) is a fixed small constant allowing boundary Harnack inside a ball excluding the other pole \(\zeta\). At \(a_{\kappa r}\), the hypotheses of (3) hold with \(s\asymp r\). The limit at \(q\) is comparable to this ratio by boundary Harnack. By interior Harnack \(g(a_{\kappa r})\asymp g(a_r)\), and doubling changes the center from \(\zeta\) to \(q\). This gives the first comparison in (2), and the Green/harmonic-measure estimate \(\mu(\Delta(q,r))\asymp r^{n-2}g(a_r)\) gives the second.

The extra uniform estimate, which allows the trace to have mass arbitrarily close to \(q\), is
\[
                    K(x,\zeta)/g(x)\le C_a\Theta(q,\zeta)            \tag{4}
\]
for \(x\) sufficiently close to \(q\) in the fixed nontangential region, and for all \(\zeta\ne q\). Put \(t=|x-q|\), \(r=|\zeta-q|\). For \(t\le c r\) (and for all sufficiently small \(t\) when \(r\) is bounded away from zero), boundary Harnack gives (4) by comparing the ratio directly to its limit at \(q\). Otherwise \(r\le t/c\), so \(|x-\zeta|\asymp_a t\) and \(d(x,\partial D)\ge a t\); (3), doubling, and \(g(x)\asymp_a g(a_t)\) give an upper bound \(C_a/[g(a_t)\mu(\Delta(q,t))]\). Monotonicity and doubling yield \(\mu(\Delta(q,r))\le C\mu(\Delta(q,t))\). Carleson applied to \(g\) at scale comparable to \(t\) gives \(g(a_r)\le Cg(a_t)\); when the radii are comparable this also follows from interior Harnack, and when they are not \(a_r\) is in the smaller ball of the Carleson bound. Now apply (2) to get (4). At the excluded atom \(\zeta=q\), (3) and \(g(x)\to0\) imply divergence of \(K(x,q)/g(x)\). Hence (1) follows from dominated convergence when the right side is finite and from Fatou's lemma when it is infinite. This is a fixed-point-in-the-boundary statement, unlike the usual relative Fatou theorem for an almost-everywhere limit with respect to the denominator's measure (e.g. [Wu 1978, Theorem 3](https://www.numdam.org/article/AIF_1978__28_4_147_0.pdf)). We make no priority claim for the separate Naïm kernel estimates; targeted searches located those ingredients, not the every-point conclusion with all positive data.

## 2. Applying the theorem to the signed square-Dini graph condition

Near 0 write \(D=\{x_n>\varphi(x')\}\), \(\varphi(0)=0\), and \(\omega(r)=\operatorname{ess\,sup}_{|x'|<r}|\nabla\varphi|\). Assume \(\int_0^\delta\omega(r)^2\,dr/r<\infty\), which implies \(\omega(r)\to0\). Fix
\[
 I(t)=\int_{t<|y'|<\delta}\frac{\varphi(y')}{|y'|^n}\,dy',\qquad
 c_n=\Gamma(n/2)/\pi^{n/2}.
\]
The problem is local. For the use of (1), restrict the domain near 0 to a small translated-height cylinder \(\{|x'|<r_0,\ 0<x_n-\varphi(x')<r_0\}\); this is NTA, being the image of a Euclidean cylinder under the ambient bi-Lipschitz vertical shear. Choose the Green pole away from 0 there.

For bounded positive harmonic \(v\) with homogeneous graph data near 0, the scalar Laplacian case of Kozlov–Maz’ya Theorem 2 and Corollary 2 gives
\[
                     v(te_n)=A_v\,t\,e^{-c_n I(t)}(1+o(1)),
                         \qquad A_v>0.                              \tag{5}
\]
Here (30) and their Example 2 use the normal derivative of the half-space Poisson kernel \(c_n x_n(|x'|^2+x_n^2)^{-n/2}\); thus their exponent is \(-c_n I(t)\), with a changed constant if the upper cutoff changes. To check applicability, restrict to small slope as required by those theorems and cut off the solution outside a small neighbourhood of 0; the right hand side is supported in an annulus. For any fixed \(p>n\), small Lipschitz constant ensures the required local \(W^{1,p}\) zero trace: a slightly wider cone containing the graph domain at each graph point has homogeneity \(\beta>1-1/p\), by continuity of the first spherical cap Dirichlet eigenvalue at the hemisphere. Comparison with its positive harmonic function, on a cap where the permitted directions stay strictly inside the cone, bounds \(v(x)\) by a constant times \(d(x,\partial D)^\beta\) near the graph. The interior gradient bound is then \(C d(x,\partial D)^{\beta-1}\), which is \(L^p\) up to the graph. Boundedness gives the mild growth assumption (56). Positivity in (5) is not inferred just from the nonnegative leading term: if the coefficient vanished, the remainder (59) with its annular source and interior mean-value bound would give \(v(te_n)=O(t^{2-o(1)})\), since \(\int_t^\delta\omega(r)\,dr/r=o(\log(1/t))\). But a slightly narrower inner cone has homogeneity \(\kappa<2\), and comparison against a positive multiple of its homogeneous harmonic function shows \(v(te_n)\ge c t^\kappa\). The multiple is chosen using the positive minimum of \(v\) on the compact spherical cap of the cone contained in the open domain. Thus the coefficient is nonzero and positive.

In particular (5) holds for the locally bounded Green function off its fixed pole. Near 0 take \(a_r\) comparable by Harnack to \(re_n\). Combining (2) and (5) shows that the normalized limit for any nonconstant \(u\) attaining a continuous local boundary minimum at 0, after subtracting \(u(0)\), is finite if and only if
\[
          \int_{0<|\zeta|<\delta_0}
                  |\zeta|^{-n}\exp(2c_n I(|\zeta|))\,
                  \nu_{u-u(0)}(d\zeta)<\infty                        \tag{6}
\]
for a sufficiently small fixed \(\delta_0\), also excluding a mass at 0. For continuous data the trace here is simply the boundary value times \(\omega^o\), including the artificial cap of the localization. If the limit is finite, it is strictly positive, and \(u(te_n)-u(0)\) has exactly the same \(t e^{-c_n I(t)}\) profile as (5), with a data-dependent positive coefficient. If it is infinite the quotient by that profile tends to \(+\infty\) instead. These statements also hold for arbitrary positive Martin data with the indicated normalization.

In particular:
- For positive homogeneous local boundary data in the sense \(v>0\) inside and \(v=0\) on the local graph, a finite strictly positive normal derivative exists exactly when \(I(t)\) has a finite limit. This part is the 2005 asymptotic specialization.
- For arbitrary nonconstant harmonic functions with continuous local minimum, the universal Hopf conclusion \(\liminf_{t\downarrow0}(u(te_n)-u(0))/t>0\) holds exactly when \(I(t)\) is bounded above. Sufficiency follows from (1) and (5), or comparison with a positive function vanishing on the graph; necessity uses that zero-graph witness. An example where boundedness is strictly weaker than convergence is the radial graph \(\varphi(y')=r\sin(\log\log(1/r))/\log(1/r)\) near \(r=|y'|=0\). Its gradient is \(O(1/\log(1/r))\), while \(I(t)\) is a constant minus \(|\mathbb S^{n-2}|\cos(\log\log(1/t))\).
- Under finite geometric integral, a finite positive inward derivative for an arbitrary continuous datum exists precisely when (6) holds. Without this trace condition a finite derivative for all data fails even for the flat half-space: \(u(x)=\operatorname{Re}(x_1+i x_n)^\alpha\), \(0<\alpha<1/2\), has minimum 0 at the origin but difference quotient \(\cos(\pi\alpha/2)t^{\alpha-1}\). The usual Hopf statement is a lower-limit inequality, as explicitly written in [Apushkinskaya–Nazarov, *The normal derivative lemma and surrounding issues*, Theorem 3.3](https://www.mathnet.ru/links/21080d0a7f56f6b93506876fe2e05c8c/rm10049_eng.pdf#page=37); no finite derivative for arbitrary boundary data is implicit in that formulation.

## 3. Fixed aperture is sharp even for continuous data in a half-space

Given any sequence \(X_j=(y_j,\delta_j)\) in the upper half-space tending to 0 with unbounded aperture \(|X_j|/\delta_j\), pass to a rapidly separated subsequence with \(r_j=|y_j|>0\), \(r_{j+1}<r_j/4\), \(\delta_j/r_j\le2^{-j-4}\), and \(j\delta_j\to0\). On the boundary sum nonnegative continuous bumps supported in \(B(y_j,\delta_j)\), equal to \(j\delta_j\) on \(B(y_j,\delta_j/2)\), and zero at 0. Their disjointness and vanishing heights give continuity. For the Poisson extension, the weighted integral \(\int f(y)|y|^{-n}dy\) is finite since the \(j\)-th term is \(O(j(\delta_j/r_j)^n)\). Hence the normal quotient at 0 converges to a finite positive limit, directly by the half-space Poisson formula. At \(X_j\), the inner ball of the \(j\)-th bump sees a fixed positive Poisson mass, so \(u(X_j)/\delta_j\ge c j\). The same comparison with the half-space Green denominator off its pole gives failure of general tangential replacement in (1). No uniform theorem on such an approach set is possible even for nonnegative continuous traces.
