# The sharp convex Pólya upper bound for all finite p and all dimensions

Research draft, December 18, 2026. The associated planar lower bound and exact triangular minimum are proved independently in [the stress companion](p-polya-planar-sharp-lower.md). Both halves refer to the same project.

Let \(1<p<\infty\), \(q=p/(p-1)\), and let \(F\) be an even norm on \(\mathbb R^n\), \(n\ge2\). For bounded open convex \(\Omega\) of positive volume put
\[
 \lambda=\inf_{0\ne v\in W^{1,p}_0(\Omega)}
       \frac{\int_\Omega F(Dv)^p}{\int_\Omega |v|^p},\qquad
 T=\left(\sup_{0\ne v\in W^{1,p}_0(\Omega)}
        \frac{(\int_\Omega |v|)^p}{\int_\Omega F(Dv)^p}\right)^{1/(p-1)}.
\]
Thus when \(F\) is smooth and elliptic, \(T=\int_\Omega u\), where \(u\) is the unique positive torsion solution \(-\operatorname{div}(F(Du)^{p-1}DF(Du))=1\), \(u|_{\partial\Omega}=0\). In the notation of Briani–Buttazzo–Prinari their torsional rigidity is \(T_p=T^{p-1}\) for \(F=|\cdot|\). Define
\[
 \pi_p=\frac{2\pi(p-1)^{1/p}}{p\sin(\pi/p)},\qquad
 L_p=(\pi_p/2)^p,\qquad
 \gamma_p=L_p/(q+1)^{p-1}.
\]
Here \(L_p\) is the first mixed Neumann–Dirichlet eigenvalue on a unit interval (reflect at the Neumann end to a Dirichlet interval of length 2).

**Theorem.** For every such \(\Omega,F,p,n\),
\[
                  \lambda(T/|\Omega|)^{p-1}\le\gamma_p.                      \tag{U}
\]
The supremum is exactly \(\gamma_p\) for every fixed \(F\), approached by collapsing slabs with thickness direction minimizing \(F\) on the Euclidean unit sphere. The inequality is strict for smooth strictly convex domains and smooth elliptic \(F\).

This answers the upper half of [Briani–Buttazzo–Prinari 2022, §7 Problem 3](https://link.springer.com/article/10.1007/s00526-021-02129-9#Sec7) for every \(n,p\); their Theorem 4.4 gives exactly \(\gamma_p\) on thin domains and asks for this value on all convex domains. For \(p=2,F=|\cdot|\), [Deng 2026 §§5–6](https://arxiv.org/html/2609.13221v1#S5) proves the planar upper by a two-factor estimate including a sine-specific integral inequality; [AIM manuscript 1028, November 2026](https://clopen.solutions/submissions/aim-1028-eigenvalue-torsion-upper-constant-aim1028/v1/) already extends that same \(p=2\) upper to all dimensions. We do not count either known Euclidean linear scope as new. Our trial uses the same torsion coordinate but estimates the denominator directly, permitting all \(p\) and anisotropies without a special-function inequality.

## 1. A torsion level-distribution inequality

Initially assume \(\Omega\) is smooth strictly convex and \(F\) is \(C^\infty\) off the origin with \(D^2(F^p)\) positive definite there. Use standard global \(C^{1,\alpha}\) and noncritical interior smoothness for its torsion solution; the needed regularity and power concavity are recorded and proved under these hypotheses in [Mosconi–Riey–Squassina, Theorem 1.1 and §5 Step 1](https://arxiv.org/pdf/2308.05069#page=22), applied to the energy density \(F^p\) and constant reaction \(f=1\). In particular \(u^{1/q}\) is concave and positive; every critical point of \(u\) is at its maximum \(M>0\). Its maximum set is convex and cannot have interior, since \(u\) cannot be constant on an open set by its weak equation. It therefore has measure zero. All levels strictly between zero and \(M\) are smooth regular levels. Set \(A=|\Omega|\), \(U=u/M\),
\[
 S(t)=|\{U>t\}|/A,\quad I(t)=\int_t^1 S(s)\,ds,\quad
 \Phi=I(0)=T/(AM), \qquad 0\le t\le1.
\]
In particular \(S(0)=1\), \(S(1-)=0\). Let \(P_F(D)=\int_{\partial D} F(n_D)\,d\mathcal H^{n-1}\) be anisotropic perimeter. For the convex superlevel domain \(D_t=\{U>t\}\), its torsion is \(u-Mt\). Writing \(g=|Du|>0\) on \(\partial D_t\), the flux and coarea identities are
\[
 A S(t)=\int_{\partial D_t} F(n_{D_t})^p g^{p-1},\qquad
 - A S'(t)= M\int_{\partial D_t}g^{-1}.
\]
The first uses \(Du=-g n_{D_t}\), evenness and the Euler identity for \(F\). Hölder with integrands \(F(n)g^{(p-1)/p}\) and \(g^{-(p-1)/p}\) implies
\[
 P_F(D_t)^q\le \frac{A^q}{M} S(t)^{q-1}(-S'(t)).                              \tag{1}
\]

The sharp Pólya perimeter/torsion bound is
\[
 T(D)\ge\frac{|D|^{q+1}}{(q+1)P_F(D)^q}                                      \tag{2}
\]
for any bounded open convex \(D\), strict in dimension \(n\ge2\). For clarity, it has the following direct web-function proof. Let \(W\) be the polar norm ball, so its support function is \(F\), and \(d_F(x)=\sup\{s:x+sW\subset\bar D\}\) in \(D\). Equivalently \(d_F(x)=\inf_{|\theta|=1}(h_D(\theta)-x\cdot\theta)/F(\theta)\). At a differentiability point an active affine function shows \(F(Dd_F)=1\). Write \(D_s=\{d_F>s\}\), \(V(s)=|D_s|\), \(P(s)=P_F(D_s)\) and let \(r\) be the inradius. Coarea gives \(V'(s)=-P(s)\) a.e.; the level surface is \(\partial D_s\) for \(0<s<r\), with \(Dd_F=-|Dd_F|n_{D_s}\) wherever the gradient is defined. We have \(V(r-)=0\): the maximizing convex set of centers has empty interior, for an open set of maximizing centers would yield an enlarged inscribed norm ball. With \(h(s)=(V(s)/P(s))^{1/(p-1)}\), the trial \(v(x)=\int_0^{d_F(x)}h(s)\,ds\) has
\[
 \int_D v=\int_0^r V(s)h(s)\,ds=\int_D F(Dv)^p.
\]
It is admissible: \(V(s)/P(s)\) is uniformly bounded by the divergence theorem applied to a fixed center and a uniform bound for \(|x|/F(n)\) on the bounded domain. The variational definition of \(T\) then bounds it below by this common integral. Changing variables from \(s\) to \(V\) gives \(\int_0^{|D|} V^q/P(s(V))^q\,dV\); monotonicity of \(P_F\) under convex inclusion gives (2). For strictness, fix \(x_0\in D\) and \(C>\sup_\theta(h_D(\theta)-x_0\cdot\theta)/F(\theta)\), also \(C>r\). The half-space description of \(d_F\) gives
\(D_s\subset x_0+(1-s/C)(\bar D-x_0)\). Mixed-volume perimeter monotonicity and homogeneity give \(P(s)\le(1-s/C)^{n-1}P(0)<P(0)\) when \(0<s<r\), proving strictness. This is the anisotropic version of the classical inner-parallel Pólya argument; the Euclidean arbitrary-\(p,n\) constant and related quantitative estimates are recorded in [Amato–Masiello–Paoli–Sannipoli 2023, (7) and Theorem 1.1](https://link.springer.com/article/10.1007/s00030-022-00822-y).

Combining (1), (2), and \(T(D_t)=AMI(t)\) shows
\[
 I(t)(-S'(t))>\frac{S(t)^2}{q+1},\quad\text{hence}\quad
       I^{q/(q+1)}\ \text{is strictly convex on }(0,1).                      \tag{3}
\]
Indeed \(I'=-S\), \(I''=-S'\), and positive constants factor out of the second derivative.

## 2. An exact mixed-eigenfunction test

Introduce the decreasing variable
\[
 y=(I(t)/\Phi)^{1/(q+1)},\qquad
 a(y)=\frac{S(t(y))}{(q+1)\Phi y}.
\]
Then
\[
 t'(y)=-y^{q-1}/a(y),\quad S(t(y))=(q+1)\Phi ya(y),\quad
 \int_0^1y^{q-1}/a(y)\,dy=1 .
\]
Since \((I^{q/(q+1)})'=-q\Phi^{q/(q+1)}a(y(t))\), the function \(a\) is increasing by (3); it is positive on \(0<y\le1\), \(ya(y)\to0\) at zero, and \(a(1)=((q+1)\Phi)^{-1}\). The increasing measure \(d(ya)\) is the distribution of \(y(U)\) up to the normalizing factor \((q+1)\Phi\).

For any Lipschitz \(H\) on \([0,1]\) with \(H(0)=0\), use \(H(U)\) as a Rayleigh trial. The flux identity and coarea give
\[
 \lambda M^{p-1}\le
 \frac{\int_0^1 S(t)|H'(t)|^p\,dt}
      {\int_{[0,1]}H(t)^p\,(-dS(t))}
 =\frac{\int_0^1 a(y)^p|f'(y)|^p\,dy}
        {\int_{[0,1]} f(y)^p\,d(ya(y))},\qquad f(y)=H(t(y)),                 \tag{4}
\]
where it suffices to use nonnegative \(H\). In the change of variables the power of \(y\) in the numerator is \(1-(q-1)(p-1)=0\); the common factor \((q+1)\Phi\) cancels. In the denominator use the push-forward of the level distribution, including endpoints (there are no endpoint atoms).

Let \(f_0\) be the positive mixed first eigenfunction on \((0,1)\) with \(f_0'(0)=0,\ f_0(1)=0\), and \(h=-f_0'>0\) on \((0,1]\). It is determined by \((h^{p-1})'=L_p f_0^{p-1}\). In particular \(h(s)\le C_p s^{q-1}\). Set
\[
                            f(y)=\int_y^1 h(s)/a(s)\,ds .
\]
This is finite at zero, by the integral identity for \(t'\), and \(H(t)=f(y(t))\) has \(H'(t)=h(y)/y^{q-1}\) and is Lipschitz, so it is an admissible trial. Its numerator in (4) is \(\int h^p\). Also, by monotonicity of \(a\),
\[
 f(y)\ge a(1)^{-1}\int_y^1h(s)\,ds = a(1)^{-1}f_0(y).
\]
The denominator is exactly \(p\int_0^1 yf^{p-1}h\,dy\) by Stieltjes integration by parts; the endpoints vanish by \(f(1)=0\), \(ya(y)\to0\), and bounded \(f\). Therefore it is bounded below by
\[
       a(1)^{1-p}p\int_0^1 yf_0^{p-1}h\,dy
       = a(1)^{1-p}\int_0^1 f_0^p\,dy .
\]
It is strict when \(a(y)<a(1)\) on \((0,1)\), as here by (3). Thus (4) bounds \(\lambda M^{p-1}\) by \(a(1)^{p-1}L_p\), strictly in the smooth case. Multiplying by \(\Phi^{p-1}\) proves (U).

For general bounded convex \(\Omega\), approximate it by smooth strictly convex outer domains between \(\Omega\) and \((1+\varepsilon)\Omega\) about an interior origin; domain monotonicity and scale factors \(T\mapsto s^{n+q}T\), \(\lambda\mapsto s^{-p}\lambda\), and \(A\mapsto s^n A\) give convergence for each factor. For any norm use smooth elliptic even norms \(F_j\) satisfying \((1-\varepsilon_j)F\le F_j\le(1+\varepsilon_j)F\), for instance rotational mollification followed by addition of \(\varepsilon_j|\cdot|\) and adjustment of \(\varepsilon_j\). The latter term gives strictly positive tangential Hessian, and \(p>1\) gives radial ellipticity for \(F_j^p\). In both variational formulas the energies are multiplicatively squeezed between the corresponding factors \((1\pm\varepsilon_j)^p\), giving convergence to (U) for all norms without claiming regularity of minimizers for nonsmooth anisotropy.

## 3. Sharp examples, also for the planar lower companion

The following elementary limiting calculation works for any even norm. Choose a Euclidean unit direction \(e\) with \(k=F(e)=\min_{|\theta|=1}F(\theta)>0\); then \(F(\xi)\ge k|\xi\cdot e|\). After a rotation use \((x,t)\) with vertical direction \(e\). For the upper example use \(E=(0,1)^{n-1}\), \(h(x)=1\). For the planar lower example use \(E=(0,1)\), \(h(x)=1-2|x-1/2|\). Let
\[
 D=\{(x,t):x\in E,\ 0<t<h(x)\},\qquad
 \Omega_\varepsilon=\{(x,\varepsilon t):(x,t)\in D\}.
\]
In rescaled variables eigenfunction energies use the derivatives \(\varepsilon D_x v+e\,v_t\), with the actual eigenvalue multiplied by \(\varepsilon^p\). The lower bound is the vertical Dirichlet inequality, since all intervals have length at most 1. For the upper bound test a fixed horizontal compact bump supported where \(h>1-\delta\) times the first Dirichlet eigenfunction on \(0<t<1-\delta\), extended by zero. Dominated convergence as \(\varepsilon\downarrow0\), followed by \(\delta\downarrow0\), gives
\(\varepsilon^p\lambda(\Omega_\varepsilon)\to k^p\pi_p^p\).

For torsion substitute \(u(x,\varepsilon t)=\varepsilon^q v_\varepsilon(x,t)\). The rescaled variational energy is \(p^{-1}\int_D F(\varepsilon D_x v+e v_t)^p-\int_D v\). It is bounded below by the energy with \(k^p|v_t|^p\), whose unique vertical minimizer in the space with zero endpoints on each fiber is
\[
                 v_0(x,t)=\frac{k^{-q}}q
                         \left((h(x)/2)^q-|t-h(x)/2|^q\right).
\]
For the wedge this is an admissible Lipschitz test vanishing on all of \(\partial D\). For the slab multiply by horizontal cutoffs tending to 1 in \(L^p(E)\), with each cutoff fixed while taking \(\varepsilon\downarrow0\), then remove them. This proves convergence of minimum energies from above as well as below. Those energies equal \(-\frac{p-1}p\int v_\varepsilon\) at a minimizer by scalar multiplication, so
\[
 \varepsilon^{-q}T(\Omega_\varepsilon)/|\Omega_\varepsilon|
 \longrightarrow \frac{k^{-q}}{2^q(q+1)}
                     \frac{\int_E h^{q+1}}{\int_E h}.
\]
These conclusions give limiting product \(\gamma_p\) for the slab and
\(\gamma_p(2/(q+2))^{p-1}\) for the wedge. Indeed the latter has \(\int h=1/2\) and \(\int h^{q+1}=1/(q+2)\). For smooth elliptic \(F\), the same example gives the sharp planar mean-to-max constant. In fact the vertical energies of \(v_\varepsilon\) approach their minimum, so strict uniform convexity of the scalar \(L^p\) energy gives \((v_\varepsilon)_t\to(v_0)_t\) in \(L^p(D)\) and vertical Poincaré gives \(v_\varepsilon\to v_0\) in \(L^p(D)\). To see the first implication, subtract the first variation at \(v_0\), see that the nonnegative \(L^p\) Bregman gap tends to zero, then use weak compactness and equality of the limiting norms (or the usual uniform convexity inequalities). It follows that \(\liminf\|v_\varepsilon\|_\infty\ge\|v_0\|_\infty=k^{-q}2^{-q}/q\). The unit-height one-dimensional strip torsion function is a supersolution with nonnegative trace on the actual boundary and gives the reverse bound by comparison. Thus the scaled maximum also converges, and the wedge mean-to-max limit is \(2q/((q+1)(q+2))\).
