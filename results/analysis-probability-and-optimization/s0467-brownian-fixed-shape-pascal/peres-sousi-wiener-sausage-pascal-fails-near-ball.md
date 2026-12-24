# The fixed-shape Brownian Pascal principle fails arbitrarily close to a ball

Research manuscript for independent checking. In every \(d\ge2\) there are bounded, strictly convex real-analytic domains arbitrarily close to the unit ball in every fixed \(C^k\) norm and a deterministic smooth path for which adding that path strictly *decreases* the expected Wiener sausage volume at a finite time. This rules out even all smooth strictly convex domains in the fixed-shape question of Peres–Sousi (2011) and Drewitz–Sousi–Sun (§5). It does not characterize the individual shapes for which Pascal holds. For continuous paths in dimension one, every open shape does satisfy the inequality.

## 1. Statement and scope

For a standard Brownian motion \(B\) from zero, put
\[
 W_D(T,f)=\mathbb E\left|\bigcup_{0\le t\le T}(D+B_t+f(t))\right|.
\]
For each \(d\ge2\) we construct strictly convex real-analytic \(D_\epsilon\) with radial functions tending to \(1\) in \(C^\infty\), and for each sufficiently small \(\epsilon>0\) a \(T>0\) and smooth deterministic \(f\) with \(f(0)=0\), such that \(W_{D_\epsilon}(T,f)<W_{D_\epsilon}(T,0)\). The path can be taken to be a smooth monotone interpolation between two constant vectors.

[Peres–Sousi, *An isoperimetric inequality for the Wiener sausage*, 2011 preprint, concluding question](https://arxiv.org/pdf/1103.6059#page=12) asks which fixed shapes have the inequality with \(f=0\). [Drewitz–Sousi–Sun, *Symmetric Rearrangements Around Infinity with Applications to Lévy Processes*, §5](https://arxiv.org/pdf/1110.5592#page=17) restates it, explicitly including continuous paths, and calls it the Pascal principle. Their isoperimetric theorems permit replacing a shape by a ball and are not contradicted here. The finite-domain exit question later in their §5 is different. Targeted searches did not locate the following fixed-shape counterexamples.

## 2. A one-jump test and its boundary-layer signal

For a bounded smooth domain write \(p_t(x)=P_x(H_D\le t)\) for the entrance probability into \(D\), including value one on \(D\), and \(u_t=1-p_t\). In the exterior these are the usual heat solutions with boundary values one and zero, respectively, and their spatial gradients extend to the smooth boundary from outside for each \(t>0\). Write \(n\) for the unit outward normal of \(D\). Fix \(s,\tau>0\). Under a jump from zero to \(w\) at time \(\tau\), center the two halves of the Brownian path at \(B_\tau\) and reverse the first half. The two centered Brownian paths, of lengths \(\tau,s\), are independent standard Brownian motions. The left-hand sausage includes \(D+B_\tau\) by openness of \(D\) and continuity up to the join, even if the jump value is defined by the right side. A spatial point \(x\) is in a sausage from zero with probability \(p_t(x)\), by symmetry of Brownian increments. Thus the two half-volumes have unchanged expectations and the total expected volume is minimized precisely by maximizing their expected overlap
\[
 J_{\tau,s}(w)=\int_{\mathbb R^d}p_\tau(x)p_s(x-w)\,dx.
\]
The bounded gradient of \(p_s\) (extended as one across \(D\), hence globally Lipschitz) and integrability of \(p_\tau\) justify differentiation:
\(\nabla J_{\tau,s}(0)=-\int p_\tau(x)\nabla p_s(x)\,dx\).
In particular, for fixed \(s>0\),
\[
 \lim_{\tau\downarrow0}\tau^{-1/2}\nabla J_{\tau,s}(0)
    =\sqrt{\frac{2}{\pi}}\int_{\partial D} n(z)\,\partial_n u_s(z)\,dS(z). \tag{1}
\]
Indeed only the exterior contributes. In a tubular collar write \(x=z+\sqrt\tau\,w n(z)\). For fixed \(w>0\), the small-time probability \(p_\tau(x)\) converges uniformly in \(z\) to \(2\bar\Phi(w)\), by Brownian scaling, the uniform tangent-half-space approximation, and the continuous distribution of the minimum of a one-dimensional Brownian motion (truncate its spatial maximum before the tangent comparison). Here \(\bar\Phi\) is the standard normal upper tail. The Gaussian maximum bound \(p_\tau(x)\le C\exp(-\operatorname{dist}(x,D)^2/(C\tau))\) dominates in the collar, and makes the contribution outside it exponentially small after integration (the domain is bounded). For fixed \(s>0\), the boundary and interior heat-gradient bounds give a bounded exterior gradient; its continuous boundary value is \(\nabla p_s(z)=-n(z)\partial_n u_s(z)\). The tubular Jacobian tends to one and \(\int_0^\infty2\bar\Phi(w)\,dw=\sqrt{2/\pi}\). This proves (1).

The flux on the right can be found from a single exterior harmonic function \(H\) vanishing on \(\partial D\). In \(d>2\), if \(H\) tends to a positive constant at infinity then \(u_s\downarrow H/H(\infty)\), by the exterior Brownian hitting representation. This convergence also holds for boundary derivatives: the difference is nonnegative, goes to zero uniformly on compact sets by Dini, and is bounded globally by the eventual hitting probability, which tends to zero at infinity. Using the killed semigroup over one time unit bounds the difference at time \(s\) by its supremum at \(s-1\) times \(u_1(x)\). Divide by the normal distance to the boundary to get uniformly vanishing normal-derivative error.

In \(d=2\), take \(H(x)=\log|x|+O(1)\) at infinity. Then, uniformly on the boundary, \((\log s)\partial_n u_s\to2\partial_n H\). To check this with the boundary limit in the estimates, put \(R_-=\sqrt s/\log s\) and \(R_+=\sqrt s\log s\). For \(x\) in a fixed exterior collar, the probability of reaching the circle of radius \(R_\pm\) before \(D\) is \(H(x)/(\log R_\pm+O(1))\), in the sense of upper and lower bounds with uniform additive constants in the log, by stopping the harmonic function. For a lower bound on survival up to \(s\), use \(R_+\); from that circle the chance of hitting \(D\) in an additional time \(s\) is at most \(C e^{-c\log^2 s}\), also giving a valid lower bound if the circle was first reached after time \(s\). For the upper bound use \(R_-\) and add the probability of avoiding both \(D\) and the circle for time \(s\). By Markov at time one, this last probability is at most \(u_1(x) C e^{-c\log^2 s}\), since each time interval of order \(R_-^2\) has uniformly positive chance of leaving the disk. Divide the resulting inequalities by normal distance and take its limit at the boundary, then use \(\log R_\pm\sim \tfrac12\log s\). This proves the claimed planar derivative limit. In either dimension, if \(\int_{\partial D}n\partial_n H\ne0\), choose large finite \(s\) and then small positive \(\tau\) in (1). Some arbitrarily small shift \(w\) then yields a strictly bigger \(J\), with linear gain in \(|w|\) along its gradient direction.

## 3. Exact nonzero flux on nearly spherical convex sets

Put \(v=d-2\). On the unit sphere with variable \(u\), take
\[
 f_2(u)=u_1^2-\frac1d,\qquad
 f_3(u)=u_1^3-\frac{3}{d+2}u_1,\qquad f=f_2+f_3 .
\]
They are spherical harmonics of degrees two and three. Define, in polar coordinates near and outside the unit sphere,
\[
H_\epsilon(r,u)=\frac{1-r^{-v}}{v}
  -\epsilon\,[r^{-v-2}f_2(u)+r^{-v-3}f_3(u)],
\]
where the first term is \(\log r\) when \(v=0\). This is exterior harmonic. Its zero near \(r=1\) defines an analytic radial graph \(r=R(u)\) by the implicit function theorem. Its interior \(D_\epsilon\) is bounded and strictly convex for small \(\epsilon\), by \(C^2\) closeness to the sphere. The exterior \(H_\epsilon\) is exactly the required harmonic function (by its boundary value, behavior at infinity, and the maximum principle). We show its outward-normal flux vector is nonzero.

Use \(\nabla\) for spherical gradient, \(d\sigma\) for spherical area, and \(L f_j=(v+j)f_j\), with \(L\) applied linearly to the two modes. Uniformly with derivatives,
\[
 R=1+\epsilon f+\epsilon^2 b+O(\epsilon^3),\qquad
 b=\frac{v+1}{2}f^2-fLf .
\]
On the graph \(H_\epsilon=0\), its normal derivative is \(H_r\sqrt{1+|\nabla R|^2/R^2}\), and \(n\,dS=(R^{v+1}u-R^v\nabla R)d\sigma\). Expanding the product gives
\[
\int_{\partial D_\epsilon} n\partial_n H_\epsilon\,dS
=\int_{\mathbb S^{d-1}}\!\!
 \left[u+\epsilon(uLf-\nabla f)
 +\epsilon^2\left\{u\!\left(-fL(L-v)f+\tfrac12|\nabla f|^2\right)
                    +(f-Lf)\nabla f-\nabla b\right\}\right]d\sigma
 +O(\epsilon^3). \tag{2}
\]
For example \(R^{v+1}H_r=1+\epsilon L f-\epsilon^2 f L(L-v)f+O(\epsilon^3)\); the remaining terms follow from \(R^{-1}=1-\epsilon f+O(\epsilon^2)\) and the displayed surface factors. The linear term integrates to zero, since \(\int\nabla f=(d-1)\int uf\) and \(f\) is orthogonal to all degree-one harmonics.

For clarity, let \(A=\int u_1 f_2 f_3\,d\sigma=\int f_3^2\,d\sigma>0\) (because \(u_1 f_2-f_3\) is a multiple of \(u_1\)). Only the cross terms contribute to the \(e_1\) component at second order, by parity. In the order of the four second-order terms of (2), their coefficients divided by \(A\) are
\[
 -(5v+13),\qquad 2v+6,\qquad 1-2v-v^2,\qquad (v+1)(v+4).
\]
These identities follow by spherical integration by parts: with \(\lambda_j=j(j+v)\),
\(\int u_1\nabla f_2\cdot\nabla f_3=\tfrac12(\lambda_2+\lambda_3-(v+1))A\),
\(\int f_2\nabla u_1\cdot\nabla f_3=(v+3)A\),
\(\int f_3\nabla u_1\cdot\nabla f_2=-2A\), and
\(\int e_1\cdot\nabla b=(v+1)\int u_1 b\). Their sum is \(-2\). Thus the \(e_1\) component of the flux is \(-2A\epsilon^2+O(\epsilon^3)\), nonzero. The argument includes \(v=0\).

## 4. A smooth path still gives strict improvement

Choose \(s,\tau\) from §§2–3 and a short shift \(w\) along the positive gradient of \(J_{\tau,s}\). The expected jump-path volume drops by \(c|w|+o(|w|)\) for some \(c>0\). Replace the jump by a smooth monotone interpolation over a window shrinking to the split time. For each Brownian path the possible extra limiting centers are only \(B_\tau+[0,w]\): uniform path continuity gives containment in shrinking neighborhoods of the compact union of the two one-sided center ranges and this segment. For a compact center set \(K\), \(K+\overline D\) and \(K+D\) have identical volumes here. Indeed at each point of their difference there is an interior tangent ball of \(K+D\) (translate a ball tangent inside the smooth domain at the representing boundary point); that difference consequently has no Lebesgue density point. Outer continuity of volume for neighborhoods of compact sets, and domination by a fixed power of the Brownian maximum plus constants, give an upper bound on the limsup of the smoothed expected volumes by the expected jump volume plus
\[
 |(D+[0,w])\setminus(D\cup(D+w))| .
\]
This error is \(o(|w|)\) uniformly along the selected fixed shift direction. Slice the convex domain parallel to \(w\). A nonempty slice is an interval of length \(a(y)>0\) for almost every \(y\) in the projection. The difference between its sweep and the union of its two endpoint intervals has length \((|w|-a(y))_+\). Integrating and dividing by \(|w|\) gives a quantity tending to zero by dominated convergence. Thus first take \(|w|\) small enough and then a sufficiently narrow smooth interpolation; strict improvement survives.

Finally, in dimension one a continuous center path has image an interval. The sausage volume is a nondecreasing function of the range width of that path, by translation invariance and monotonicity of interval Minkowski addition. Anderson's Gaussian inequality on the symmetric convex event that all pairwise differences at finitely many sampling times have absolute value at most \(r\), followed by dense sampling, shows that the width of \(B+f\) stochastically dominates the width of \(B\) for continuous deterministic \(f\). This gives \(W_D(T,f)\ge W_D(T,0)\) for every open \(D\subset\mathbb R\), allowing extended expectations. It is not a classification for discontinuous paths.