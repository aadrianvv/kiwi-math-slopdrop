# Sharp inward harmonic extension for finite-height cylinders
Research manuscript, 19 December 2026. Answers Gardiner–Render's Questions 1–3 (2018) negatively as stated, and gives the optimal inward boundary in Questions 1 and 3.

## 1. Statements and prior scope

Write \(x=(x',z)\in\mathbb R^{p}\times\mathbb R\), \(p=N-1\ge2\), and \(r=|x'|\). Let \(a>0\). For \(1<b<\infty\) suppose \(h\) is harmonic on \(\{1<r<b,\ |z|<a\}\) and continuously zero on both cylindrical walls (no condition on the end caps). For \(b=\infty\) suppose \(h\) is harmonic on the full finite-height exterior \(\{1<r,\ |z|<a\}\) and continuously zero on its inner wall.

Put
\[
 P(v)=\int_v^1\sqrt{s^{-2}-1}\,ds\quad(0<v<1),\qquad P(v)=0\quad(v\ge1),
 \qquad
 T_b(r)=\max_{q\in[1/b,1]}\frac{P(qr)-2P(q)}q\quad(0<r<1).
 \tag{1}
\]
For \(b=\infty\), interpret the range as \(0<q\le1\); the maximum is still attained. Set \(T_b(r)=0\) for \(r\ge1\). Every such \(h\) extends harmonically to
\[
 \mathcal D_b=\{r>0,\ |z|<a,\ T_b(r)<a-|z|\}.
 \tag{2}
\]
For **every point** on the inward boundary \(0<r<1,\ |z|<a,\ T_b(r)=a-|z|\), there is an admissible \(h\) whose extension tends to \(-\infty\) along the inward radial approach from (2) at that fixed \(z\) and direction. In particular the entire punctured slab is not a universal extension domain in either model.

These are literally [Questions 1 and 3 of Gardiner–Render, *Extension results for harmonic functions which vanish on cylindrical surfaces* (2018), §3, pp. 6–7 of the author manuscript](https://researchrepository.ucd.ie/server/api/core/bitstreams/4f30a1be-c5e2-485e-832d-7d30ee045c45/content#page=8). Their Question 2 demands a continuous \(\psi:[-a,a]\to(0,1)\) independent of \(h\) for a finite annular collar with upper radius \(\phi:[-a,a]\to(1,\infty)\), only the inner cylinder zero. That question is also negative: \(\max\psi<1\), whereas the radius solving \(T_\infty(r)=a-|z|\) approaches 1 as \(|z|\uparrow a\). Restrict an exterior witness in (2), singular at such a point with \(r>\max\psi\), to the proposed original collar. A putative extension agrees with it from near \(r=1\) along that radial approach by analytic uniqueness. The distinction between half-height finite and infinite, and between an endpoint-inclusive strictly smaller \(\psi\) and a radius allowed to approach 1 at the caps, is essential.

**Prior scope.** [Gardiner–Render, *Harmonic functions which vanish on coaxial cylinders* (2019), Theorem 19 and Theorem 1](https://arxiv.org/abs/1705.09237) give the smaller finite-height region \(r>\exp((|z|-a)/b)\), and full punctured extension at infinite height. Indeed \(T_b(r)<b\log(1/r)\) for every \(0<r<1\): \(P(qr)-P(q)=\int_r^1\sqrt{(s^{-2}-q^2)_+}\,ds<\log(1/r)\), and \(q\ge1/b\). [Gardiner–Render (2021), DOI:10.1090/proc/15172](https://doi.org/10.1090/proc/15172) prove sharp inward extension to \(r>1/b\) for the infinite-height one-wall annulus and give the punctured-space consequence for the infinite-height exterior; we use the annulus theorem as quoted in their [2024-online/2026 author survey, Theorem 4, Example 5, Corollary 6 and Theorem 9](https://www.sciencedirect.com/science/article/pii/S0723086924000896?via%3Dihub). Those stated results do not give the finite-height boundary (2). The 2021 publisher full text could not be retrieved in this check; the authors' later full survey was checked. The main quantitative contribution is the exact finite-height extension domain, not either infinite-height result.

The maximum in (1) is continuous and strictly decreasing on \(0<r<1\), with limits \(+\infty\) and 0 at the respective endpoints. To see the only noncompact point, \(P(t)=-\log t+\log 2-1+O(t^2)\) at zero, so the numerator in (1) tends uniformly to \(-\infty\) as \(q\downarrow0\) on compact \(r\)-intervals in \((0,1]\). For fixed \(q\le1\) the displayed branch strictly decreases on \(0<r<1\); the \(q=1\) branch is \(P(r)>0\) and diverges at zero. At \(r=1\) the maximum is 0. For every \(r<1\), no maximizing \(q\) equals 1: the left derivative of \((P(qr)-2P(q))/q\) there is \(rP'(r)-P(r)<0\). Finally allowing \(q>1\) would not increase the maximum, since \(P(qr)/q\le P(r)\) there.

## 2. A uniform elementary radial transfer estimate

For a degree-\(n\) spherical harmonic \(Y\) on \(S^{p-1}\), direct separation of the Laplace equation gives the harmonic mode
\[
 r^{-(p-1)/2} y(r)Y(x'/r)e^{\pm\lambda z},\qquad
 -y''+\frac{\kappa_n^2}{r^2}y=\lambda^2 y,\quad
 \kappa_n^2=(n+(p-2)/2)^2-\tfrac14 .
 \tag{3}
\]
For \(n\ge1\) write \(\kappa=\kappa_n>0\), \(q=\lambda/\kappa\), and \(V(s)=s^{-2}-q^2\). For general solutions, on any fixed compact positive radial interval and any \(\epsilon>0\), transfer in either radial direction costs at most a constant \(C_\epsilon\), times polynomial endpoint norm factors, times
\[
 \exp\left[\kappa\int(\sqrt{V_+(s)}+\epsilon)\,ds\right].
 \tag{4}
\]
For a proof put \(R=(|V|+\epsilon^2)^{1/2}\) and \(X=(Ry,y'/\kappa)\). The diagonal of the system for \(X\) is \((R'/R,0)\), and its off-diagonal entries are \(\kappa R\) and \(\kappa V/R\). The symmetric off-diagonal is \(\kappa(R+V/R)/2\), nonnegative and at most \(\kappa(\sqrt{V_+}+\epsilon)\). Also \(|R'/R|\le C/\epsilon^2\) a.e., uniformly in \(q\). Bounding the absolute logarithmic derivative of \(\|X\|\) gives (4), with endpoint factors bounded by constants times \(1+q\) or \(\epsilon^{-1}\). The norm estimate is valid at turning points by absolute continuity.

We also need the reverse exponential bound when \(V\ge0\). If at the start of an interval, in its orientation, \(y,y'\ge0\), the two components at the end dominate the solution with constant potential \(\inf V\) and the same start. This is immediate from the Volterra formula for \(y''=\kappa^2 V y\) with nonnegative data; the derivative comparison follows by integration. Each component is thus multiplied by at least \(\cosh(\kappa\,\text{length}\,\sqrt{\inf V})\) when compared to its own starting value. A fixed sufficiently fine partition and \(\cosh u\ge e^u/2\) give the matching lower action exponent with error \(\epsilon\kappa\) and a fixed constant. More precisely \(\sqrt{V_+}\) has a common \(1/2\)-Hölder modulus on positive compact radial intervals, independent of \(q\), so the lower Riemann sums approximate the integral uniformly, including variable turning point endpoints. If the value starts at zero and the derivative is \(d>0\), first traverse a fixed short segment on which the value grows to at least its length times \(d\), at the cost of arbitrarily small lost action. For \(\kappa\) fixed and \(\lambda\to\infty\), including the possibly nonpositive \(\kappa_0^2\), transfer is polynomially bounded on every such interval: use \((y,y'/\lambda)\), whose large constant part is skew and whose symmetric part is \(O(1/\lambda)\).

## 3. Finite annulus: upper continuation and exact obstruction

Let \(y_{n,j}\) be the real \(L^2([1,b],dr)\)-normalized Dirichlet radial eigenfunctions in (3), with \(\lambda_{n,j}>0\). Min–max gives for \(n\ge1\)
\[
 \lambda_{n,j}^2\ge \kappa_n^2/b^2 + \bigl(\pi j/(b-1)\bigr)^2 .
 \tag{5}
\]
The product angular/radial modes, with the displayed conjugating factor, form an orthonormal Dirichlet eigenbasis of the annulus. For any \(0<c<a\), expand \(h\) on each transverse slice. By standard local smooth Dirichlet boundary regularity on the two smooth walls, on a shorter closed substrip Green's identity applies up to those walls. Each coefficient satisfies \(f''=\lambda^2 f\) and therefore equals \(A e^{\lambda z}+B e^{-\lambda z}\), with \(|A|+|B|\le C_{h,c}e^{-c\lambda}\) by the values at \(z=\pm c\). The constant is uniform since the slice \(L^2\) norms are bounded there and the first eigenvalue is positive.

On \([1,b]\), \(|y'|\) is polynomially bounded in \(1+\lambda+\kappa\). Indeed \(\|y'\|_2\le\lambda\) when \(\kappa^2\ge0\), \(\|y''\|_2\le \lambda^2+\kappa^2\), and the elementary interval \(H^1\) supremum bound applies to \(y'\). For \(n=0,\kappa_0^2<0\), insert \(|\kappa_0^2|\) in these same bounds. If \(q<1\), choose the sign so \(y'(1)>0\). Up to the turning radius \(1/q\le b\), \(y,y'>0\) in the interior, and the lower transfer estimate for \(y'\) over \([1,1/q]\) gives
\[
 |y'(1)|\le C_\epsilon(1+\lambda+\kappa)^C
              \exp[-\kappa(P(q)-\epsilon)] .
 \tag{6}
\]
For \(q\ge1\) the same estimate holds directly with \(P(q)=0\). Consequently inward transfer (4) yields, uniformly on compact \(r\)-intervals in \((0,1]\),
\[
 |y(r)|\le C_\epsilon(1+\lambda+\kappa)^C
     \exp[\kappa(P(qr)-2P(q)+\epsilon)] .
 \tag{7}
\]
Here the extra \(\epsilon\) absorbs the fixed lengths in both estimates and \(\int_r^1\sqrt{V_+}=P(qr)-P(q)\). Beyond \(b\) there is no further positive action, by (5); using the initial data at \(b\), the bound is polynomial times \(e^{\epsilon\kappa}\) on radial compact intervals. On \([1,b]\) polynomial bounds follow directly from the energy; \(n=0\) is covered by the fixed-\(\kappa\) estimate in §2.

Since \(q\ge1/b\), (7) is polynomial times \(e^{\lambda(T_b(r)+b\epsilon)}\). The number of all modes with \(\lambda\le L\) is at most polynomial in \(L\) by (5), the fixed \(n=0\) comparison and the polynomial dimensions of the degree-\(n\) spherical-harmonic spaces. Their \(L^2\)-normalized angular members have polynomial supremum by the spherical addition identity. On any compact subset of (2) choose \(c<a\) close enough to \(a\), and \(\epsilon>0\) small enough, for the factor from axial coefficients to dominate uniformly by \(e^{-\delta\lambda}\) for some \(\delta>0\). The sum of extended harmonic modes converges uniformly there and is harmonic by the mean-value property. It agrees with \(h\) on the original annulus by transverse \(L^2\) uniqueness, and proves the upper statement.

Now fix a boundary point \((r_0\omega_0,z_0)\), and choose its maximizing \(q_*\in[1/b,1)\). There are radial eigenvalues \(\lambda_{n,j(n)}\) with \(\lambda_{n,j(n)}/\kappa_n\to q_*\). For the endpoint \(q_*=1/b\), use the first eigenvalue: the lower bound is (5) and a fixed Rayleigh test supported in a small interval near \(b\) gives the upper limit \(1/b\). For any larger \(q_*\), the Dirichlet/Neumann bracketing count at threshold \(\kappa_n Q\), divided by \(\kappa_n\), tends to
\[
 \pi^{-1}\int_1^b \sqrt{(Q^2-s^{-2})_+}\,ds .
\]
Indeed split into a fixed fine partition, freeze \(s^{-2}\) at its two extrema on each subinterval between the Dirichlet and Neumann direct sums, apply the elementary constant-potential counts there (integer rounding contributes \(O(1)\) per piece), then refine the partition. The limiting count is continuous and strictly increasing for \(Q>1/b\), which supplies the eigenvalues approaching any such \(q_*\).

For these chosen eigenfunctions \(q_n<1\) eventually. With \(d=y'(1)>0\), forward transfer (4) over \([1,b]\) and \(\|y\|_2=1\) give \(d\ge C_\epsilon^{-1}(1+\lambda+\kappa)^{-C}\exp[-\kappa(P(q_n)+\epsilon)]\). The lower inward estimate for the positive function \(-y(1-s)\) of the reversed radial variable \(s\) then combines with (7) to yield
\[
 \log |y_{n,j(n)}(r_0)|/\kappa_n
       \longrightarrow P(q_* r_0)-2P(q_*) .          \tag{8}
\]
At the fixed direction choose \(Y_n(\omega)=\operatorname{Re}((\omega\cdot\omega_0)+i(\omega\cdot v))^n\) with \(v\perp\omega_0\) a unit vector. Then \(|Y_n|\le1\) and \(Y_n(\omega_0)=1\). Form a sum of the modes in (3) with axial factor \(\cosh(\lambda_{n,j(n)} z)\) and positive multipliers
\[
 a_n=\left[r_0^{-(p-1)/2}|y_{n,j(n)}(r_0)|
                          \cosh(\lambda_{n,j(n)} z_0)\right]^{-1}.
\]
By (8) and the boundary equality, \(\log a_n=-a\lambda_{n,j(n)}+o(\lambda_{n,j(n)})\). Thus the original series converges locally uniformly up to the lateral walls in the strip and vanishes on both; its extension is the same series by the previous estimates. For \(r_0<r<1\) at \((\omega_0,z_0)\) each term is negative and increases in magnitude as \(r\downarrow r_0\), since \(-y(1-s)\) is positive and increasing in \(s\), as is the positive radial prefactor. Every term tends to \(-1\). The sum tends to \(-\infty\) by monotone convergence. This gives pointwise sharpness without having to infer a singularity from a whole-circle Fourier obstruction.

## 4. Full finite-height exterior

For upper continuation, fix \(0<c<a\) and \(b>1\), and solve the bounded Dirichlet problem on the *infinite-height* annulus with inner data zero and outer data \(h(b,\omega,z)\chi(z)\), where the continuous compactly supported cutoff is one on \([-c,c]\) and vanishes outside \((-a,a)\). Existence follows, for example, by zero-capped bounded-annulus exhaustions: the maximum principle bounds them, harmonic compactness gives an interior limit, and local smooth-wall barriers give the prescribed continuous lateral data. The cited 2021 inward theorem extends this function to the infinite annulus \(1/b<r<b\). Subtracting its restriction leaves original data zero on both walls for \(|z|<c\), so §3 extends the difference to its sharp finite annular region with \(a\) replaced by \(c\). On the overlap one can add back the continued infinite-height solution. Given an inward point with \(T_\infty(r)<a-|z|\), choose \(c\) with \(T_\infty(r)<c-|z|\) and \(b>1/r\); \(T_b\le T_\infty\) proves extension across that point. All these continuations glue because each overlap in the inward region connects radially back to its original exterior overlap at the same \(z\), with \(r<b\) for both continuations. This proves (2) for the exterior model.

For sharpness let \(q_*\in(0,1)\) maximize (1) at \(r_0\), take \(\lambda_n=q_*\kappa_n\), and in (3) solve \(y_n(1)=0,\ y_n'(1)=1\), now imposing no outer wall. On every fixed outer radial compact interval the action of (4) is at most \(P(q_*)\); inward the positive solution in reversed radius has the exact exponential action by §2:
\[
 \log|y_n(r_0)|/\kappa_n\longrightarrow P(q_*r_0)-P(q_*).
\]
Use the same angle and height factors and normalize each term to \(-1\) at the boundary point, exactly as above. The coefficient now includes the extra outer transfer \(P(q_*)\) in the convergence test: for exterior compact radii and \(|z|<a\), the total exponent divided by \(\kappa_n\) is at most
\[
 P(q_*)-[P(q_*r_0)-P(q_*)]-q_*|z_0|+q_*|z|+o(1)
      =-q_*(a-|z|)+o(1),
\]
with arbitrarily small additional error in (4). This proves original convergence, including the zero inner wall. In the inward region (2) the same estimate with inward action \(P(q_*r)-P(q_*)\) gives local uniform convergence because \([P(q_*r)-2P(q_*)]/q_*\le T_\infty(r)\). At fixed \((\omega_0,z_0)\) the terms again approach \(-1\) monotonically as \(r\downarrow r_0\), proving a singularity at the stated point.
