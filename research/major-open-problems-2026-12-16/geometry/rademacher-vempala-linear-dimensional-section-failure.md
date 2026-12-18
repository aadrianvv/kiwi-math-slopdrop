# Random sections of any fixed proportional dimension can miss nonconvexity

Companion to the [two-plane Rademacher–Vempala counterexample](rademacher-vempala-random-plane-convexity-counterexample.md), 18 December 2026. Proof checked independently internally; not externally refereed. The historical conjecture tested two samples; this is a stronger obstruction for the same sampled-span scheme, not a statement about arbitrary property testers.

**Theorem.** Fix \(0<\gamma<1\). For all sufficiently large \(n\) there is an origin-symmetric, real-analytically bounded starbody \(S_n\subset\mathbb R^n\) at relative symmetric-difference distance at least \(d_\gamma>0\) from every convex set, such that the linear span \(E\) of \(k=\lfloor\gamma n\rfloor\) independent uniform-in-volume samples satisfies
\[
             \Pr\{S_n\cap E\ \text{is not convex}\}\le C_\gamma e^{-c_\gamma n}.
\]
In particular the affine span of the same samples and the spans of any subsets also have convex sections on this event. The constants are not uniform as \(\gamma\uparrow1\). As in the base note, the overlap with [Blais–Bommireddi 2020](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.18) is the waist-based volume obstruction; their tests see only the sample hull or a segment, not the entire linear section.

## 1. A rescaled persistent waist

Fix \(0<\kappa\le1\), chosen sufficiently small depending on \(\gamma\) below. Put \(\alpha_n=1/2+\kappa/\sqrt n\) and take the unit sublevel starbody of
\[
 g_n(x)=|x|-\alpha_n x_1^2/|x|,\qquad g_n(0)=0.
\]
This is even with positive analytic radial function on the sphere. Write \(R_n(z)\) for the transverse radius at height \(z=x_1\). As in the base note,
\[
 R_n(z)^2=\frac{1+\sqrt{1+4\alpha_n z^2}}2-(1-\alpha_n)z^2
\]
on \(|z|\le1/(1-\alpha_n)\), with empty slices outside. For \(u=n^{1/4}z\) put \(D_n(u)=R_n(n^{-1/4}u)^{n-1}\) (zero outside the height support). Taylor expansion on fixed \(u\)-compact sets gives
\[
 R_n(n^{-1/4}u)^2
 =1+\frac{2\kappa u^2-u^4/4}{n}+O_{\kappa,u}(n^{-3/2}),
 \qquad D_n(u)\longrightarrow F_\kappa(u):=e^{\kappa u^2-u^4/8}.
 \tag{1}
\]
The convergence is locally uniform. Moreover
\[
 R_n(z)^2=1+(2\alpha_n-1)z^2-
 \frac{4\alpha_n^2 z^4}{(1+\sqrt{1+4\alpha_n z^2})^2}.
\]
For large \(n\), \(\alpha_n\le3/5\) and the height support lies in \([-5/2,5/2]\). The last coefficient of \(z^4\) is bounded below there by an absolute positive constant. Thus \(\log R_n^2\le R_n^2-1\) yields \(D_n(u)\le e^{\kappa u^2-c u^4}\) on the whole support. This proves \(L^1\) convergence as well.

For every \(\kappa>0\), \(F_\kappa\) has strict maxima \(e^{2\kappa^2}>1\) at \(\pm2\sqrt\kappa\) and equals one at zero. Take a small \(\Delta>0\) and disjoint fixed intervals \(I_\pm\) about the maxima of common length \(l>0\), and \(J\) about zero of length \(j>0\), so \(I_-<J<I_+\), \(\min_{I_\pm}F_\kappa\ge1+3\Delta\) and \(\max_J F_\kappa\le1+\Delta\). For all large \(n\), the corresponding bounds for \(D_n\) are \(1+5\Delta/2\) and \(1+3\Delta/2\).

Write \(v_{n-1}=|B_2^{n-1}|\) and choose \(d=\min(l\Delta,j\Delta)/4>0\). If \(|C\triangle S_n|<d v_{n-1}n^{-1/4}\) for a compact convex \(C\), then on each physical height band \(n^{-1/4}I_\pm\) the average slice volume of \(C\) is at least \(v_{n-1}(1+9\Delta/4)\). Pick one slice in each band of volume at least \(v_{n-1}(1+2\Delta)\). Brunn–Minkowski implies the latter lower bound at every intermediate height, including \(n^{-1/4}J\), whose \(S_n\) slices have volumes at most \(v_{n-1}(1+3\Delta/2)\). This forces excess at least \(j\Delta v_{n-1}n^{-1/4}/2\), a contradiction. Finally \(|S_n|/(v_{n-1}n^{-1/4})=\int D_n\to\int F_\kappa\in(0,\infty)\), proving the relative distance with a positive constant depending on the fixed \(\kappa\).

## 2. Sampling and Gram lower bound for any proportional fraction

The direction of a uniform-volume point can be written \(t e_1+\sqrt{1-t^2}\,w\), with \(w\) independent and uniform on \(S^{n-2}\). The latitude \(t\) has density proportional to
\[
 R_{\perp,n}(t)^{n-3}(1-\alpha_n t^2)^{-3},\qquad
 R_{\perp,n}(t)^2=\frac{1-t^2}{(1-\alpha_n t^2)^2}.
\]
For \(v=t^2\) one has
\[
 R_{\perp,n}(t)^2-1
 =\frac{(2\alpha_n-1)v-\alpha_n^2 v^2}{(1-\alpha_n v)^2}
 \le C\kappa v/\sqrt n-v^2/4.
\]
Consequently for \(u=n^{1/4}t\) the unnormalized rescaled density is bounded by \(C e^{C u^2-c u^4}\), uniformly for \(0<\kappa\le1\) and large \(n\). Its integral is bounded below uniformly: on \(|u|\le1\) the exact expression gives \(R_{\perp,n}^2\ge1-C/n\). We obtain constants \(M,C,c>0\), independent of \(\kappa\), with
\[
 \mathbb E e^{\sqrt n t^2}\le M,\qquad
 \Pr\{|t|>1/2\}\le C e^{-cn}.
 \tag{2}
\]
The second uses the quartic tail at \(|u|>n^{1/4}/2\).

For \(k=\lfloor\gamma n\rfloor\), the Gram matrix of the independent transverse directions \(w_i\) has minimum eigenvalue at least \(\lambda_\gamma>0\) except with probability \(O_\gamma(e^{-c_\gamma n})\). Here is an elementary bound sufficient for every fixed \(\gamma<1\). Normalize the columns of an \((n-1)\times k\) independent standard Gaussian matrix \(G\). A \(1/4\)-net of the unit sphere in \(\mathbb R^k\), of size at most \(9^k\), and Gaussian norm tails give \(\|G\|\le L\sqrt{n-1}\) except with exponentially small probability, for a large absolute \(L\). On this event a unit vector mapped to length less than \(\tau\sqrt{n-1}\) would give, in a \(\tau/(2L)\)-net of size \((C_L/\tau)^k\), a vector mapped to length at most \(3\tau\sqrt{n-1}/2\). For a fixed net vector the probability is at most \((C\tau)^{n-1}\) by maximum Gaussian density times the volume of that ball. For some \(\gamma'<1\) one has \(k\le\gamma'(n-1)\) for large \(n\); choosing a small fixed \(\tau\) depending on \(\gamma'\) makes the net union bound exponentially small. Column lengths are at most \(L\sqrt{n-1}\), so the normalized Gram minimum is at least \(\lambda_\gamma=(\tau/L)^2\).

With all \(|t_i|\le1/2\), put \(B=\sum_i t_i^2/(1-t_i^2)\le(4/3)\sum_i t_i^2\). Equation (2), independence and exponential Markov give
\[
 \Pr\left\{\sum_i\sqrt n\,t_i^2>\frac{3\lambda_\gamma n}{8\kappa}\right\}
 \le \exp\!\left(-\frac{3\lambda_\gamma n}{8\kappa}+k\log M\right).
\]
Choose \(0<\kappa\le1\) sufficiently small that this is exponentially small (e.g. \(3\lambda_\gamma/(8\kappa)\ge1+\log M\)). Including the maximum-latitude event, with exponentially high probability \(B\le\lambda_\gamma\sqrt n/(2\kappa)\) and the Gram lower bound holds.

## 3. Convexity on the whole sampled span

For any combination of the sampled directions, the squared axial component is at most \(B\sum_i b_i^2(1-t_i^2)\) by weighted Cauchy–Schwarz, and its squared transverse norm is at least \(\lambda_\gamma\sum_i b_i^2(1-t_i^2)\). Thus for their span \(E\),
\[
 a^2=|P_Ee_1|^2
 \le\frac{B}{B+\lambda_\gamma}
 \le\frac1{1+2\kappa/\sqrt n}=\frac1{2\alpha_n}.
\]
Each two-plane inside \(E\) has squared axial projection at most \(a^2\). The circle Hessian calculation in the base note (valid for every \(\alpha_n\)) makes the gauge convex on every such two-plane, hence on \(E\) itself: any two points and their segment lie in a linear subspace of dimension at most two. This proves the probability assertion.
