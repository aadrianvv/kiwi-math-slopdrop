# The value distribution is determined by the effective Hamiltonian for nonquadratic power kinetics

Research draft, 17 December 2026. Independent proof check passed; external review and priority confirmation pending.

**Theorem.** Let \(\Gamma\) be a full lattice in \(\mathbb R^d\), and use normalized Haar measure on \(\mathbb T_\Gamma=\mathbb R^d/\Gamma\). Fix \(m>1\) with \(m\ne2\). For every real \(V\in C^\infty(\mathbb T_\Gamma)\), its value distribution \(V_\#dx\) is determined by the effective Hamiltonian \(\alpha_{m,V}\) associated with
\[
 H(p,x)=\frac{|p|^m}{m}+V(x).
\]
In dimension \(d\ge2\), the high-momentum expansions along the rays in an angular set of positive measure on a single generic great circle already suffice. No Fourier support restriction is needed. The method does not prove the quadratic-kinetic conjecture.

## 1. Real high-momentum coefficients

For any smooth periodic real test \(\phi\), touching a periodic viscosity corrector from above and below gives
\[
 \min_x\big\{|p+D\phi(x)|^m/m+V(x)\big\}
 \le \alpha_{m,V}(p)\le
 \max_x\big\{|p+D\phi(x)|^m/m+V(x)\big\}.
 \tag{1}
\]
Write \(\langle f\rangle=\int_{\mathbb T_\Gamma} f\), and let
\(\Gamma^*=\{k:k\cdot\Gamma\subset\mathbb Z\}\). A real unit vector \(Q\) is Diophantine here if \(|Q\cdot k|\ge c_Q(1+|k|)^{-\tau_Q}\) for every \(0\ne k\in\Gamma^*\), for some \(c_Q>0,\tau_Q<\infty\).

At \(p=RQ\) put \(\epsilon=R^{-m}\). The identity \(R^{-m}|R(Q+D\omega)|^m/m=|Q+D\omega|^m/m\) permits the following recursion, with the \(h_j\) chosen mean zero:
\[
 \begin{aligned}
 F_1&=V,\\
 F_j&=[\epsilon^j]\frac1m
  \left|Q+\sum_{i<j}\epsilon^i Dh_i\right|^m
       \quad(j\ge2),\\
 a_j(Q)&=\langle F_j\rangle,\qquad
 Q\cdot Dh_j=a_j(Q)-F_j .
 \end{aligned}
 \tag{2}
\]
The coefficient notation is Taylor expansion at the real unit vector \(Q\). Solve each equation by Fourier division at \(k\ne0\). The constant \(2\pi i\) in Fourier differentiation cancels from the vector-gradient multiplier:
\[
 (Dh_j)_k=-\frac{k(F_j)_k}{Q\cdot k}.
 \tag{3}
\]
Polynomial Diophantine denominators preserve smoothness; reality is preserved since the opposite Fourier coefficients are conjugates. The contribution of the new \(h_j\) to the \(j\)-th kinetic coefficient is \(Q\cdot Dh_j\), since \(\nabla(|p|^m/m)|_{p=Q}=Q\).

For each fixed Diophantine \(Q\) and every \(N\), test (1) with \(\phi=R\sum_{j=1}^{N}\epsilon^j h_j\) and scale by \(R^{-m}\) to get
\[
 R^{-m}\alpha_{m,V}(RQ)
   =\frac1m+\sum_{j=1}^N a_j(Q)\epsilon^j
       +O_{Q,V,m,N}(\epsilon^{N+1}).
 \tag{4}
\]
Indeed, the finite smooth test satisfies the scaled cell equation to this uniform order in \(x\); real Taylor expansion is confined to a fixed neighborhood of the unit vector \(Q\) away from zero. The constants in (4) need not be uniform in \(Q\). The data determine every successive coefficient at each fixed admissible ray.

Choose orthonormal real \(u,v\) with \(u\) Diophantine and set \(Q_\theta=u\cos\theta+v\sin\theta\). Such \(u\) exist: for \(s>d\), the spherical measure of \(\{|u\cdot k|<|k|^{-s}\}\) is \(O(|k|^{-s-1})\) for large \(k\), and one applies Borel–Cantelli and excludes the countable set of exact-orthogonality hyperplanes. For this great circle, write \(A_k=(u+iv)\cdot k\), so \(|A_k|\ge|u\cdot k|\ge c(1+|k|)^{-s}\). On \([0,\pi]\), \(Q_\theta\cdot k\) is a shifted cosine of amplitude \(|A_k|\); the set where its absolute value is below \((1+|k|)^{-\tau}\) has measure \(O((1+|k|)^{-(\tau-s)})\). Choosing \(\tau>s+d\) and excluding the countable exact zeros gives that \(Q_\theta\) is Diophantine for almost every angle. All these usable angles are independent of \(V\).

## 2. Holomorphic coefficient functions on the disk

Use the bilinear extension of the Euclidean dot product, with no complex conjugation of its input vectors. For \(z\) in the open unit disk put
\[
 K(z)=u+iv+z(u-iv),\qquad K(z)\cdot K(z)=4z .
\]
Formally \(Q_z=K(z)/(2\sqrt z)\) has \(Q_z\cdot Q_z=1\). We do not need a branch at zero: the normalized gradient coefficient is denoted \(G_j\), so in the formal recursion \(Dh_j=\sqrt z\,G_j\) and every expression uses only the branch-free products
\[
 Q_z\cdot Dh_j=\tfrac12 K(z)\cdot G_j,\qquad
 Dh_i\cdot Dh_j=z\,G_i\cdot G_j .
\]
Accordingly define
\[
 \begin{aligned}
 {\cal F}_1(z,x)&=V(x),\\
 {\cal F}_j(z,x)&=[\epsilon^j]\frac1m
 \left(1+\sum_{i<j}\epsilon^i K(z)\cdot G_i
       +z\sum_{i,l<j}\epsilon^{i+l}G_i\cdot G_l\right)^{m/2}
       \quad(j\ge2),\\
 {\cal A}_j(z)&=\langle{\cal F}_j(z)\rangle,\qquad
 (G_j)_k(z)=-\frac{2k({\cal F}_j)_k(z)}
                        {A_k+\overline{A_k}z}\quad(k\ne0),\qquad
 (G_j)_0=0 .
 \end{aligned}
 \tag{5}
\]
Powers refer to the formal binomial at constant term 1, so each \({\cal F}_j\) is a finite polynomial in preceding fields. For \(|z|\le r<1\), the denominator in (5) is at least \((1-r)|A_k|\ge (1-r)c(1+|k|)^{-s}\), and has no interior zero.

Here is convergence through the frequency convolutions, not just termwise analyticity. Inductively \({\cal F}_j\) is holomorphic in \(z\), smooth in \(x\), with all \(C^a\) norms in \(x\) bounded on each disk \(|z|\le r<1\): this holds for \(V\), and is preserved by each finite product in (5). Its \(k\)-th Fourier coefficient is holomorphic and bounded there by \(C_{r,N}(1+|k|)^{-N}\) for each \(N\), by repeated differentiation in \(x\). The multiplier producing \(G_j\) grows at most \(C_r(1+|k|)^{s+1}\). For any fixed \(a\), choose \(N>s+1+a+d\) so the differentiated Fourier series of \(G_j\) converges normally on this disk, uniformly in \(x\). It defines the required holomorphic \(C^a\)-valued field; in particular there is no distributional product in (5). Induction gives the claim at every finite order, and \({\cal A}_j\) is holomorphic on the whole disk. No convergence in \(\epsilon\) of the infinite corrector series is asserted or needed.

Fix a usable \(Q_\theta\), and write \(z_0=e^{2i\theta}\). On any closed nontangential approach region \(|z-z_0|\le M(1-|z|)\), let \(\zeta_k=-A_k/\overline{A_k}\). Then
\[
 |z_0-\zeta_k|\le |z_0-z|+|z-\zeta_k|
                \le (M+1)|z-\zeta_k|,
\quad
 |A_k+\overline{A_k}z|\ge \frac{2|Q_\theta\cdot k|}{M+1}.
 \tag{6}
\]
Consequently the same Fourier induction works uniformly on this region, now with exponent \(\tau_Q\) and constants depending on \(M,Q_\theta\). More explicitly, if all previous fields have uniform \(C^a\) bounds for every \(a\) and converge nontangentially in all those norms, the finite products defining \({\cal F}_j\) do too. The summable derivative majorants from (6) then pass the limit through the series for \(G_j\), giving the same uniform bounds and convergence one level later. At the boundary choose \(\sqrt{z_0}=e^{i\theta}\), so \(K(z_0)/(2\sqrt{z_0})=Q_\theta\). The boundary recursion is exactly (2)–(3) with \(Dh_j=\sqrt{z_0}G_j(z_0)\). Thus \({\cal A}_j\) has the nontangential boundary value \(a_j(Q_\theta)\) on the full-measure set of usable angles.

If two potentials give the same data in (4) on a positive-measure angular set, the differences in their functions \({\cal A}_j\) have nontangential limit zero at a positive-measure set on the unit circle, after removing the null Diophantine exception. By the Luzin–Privalov boundary uniqueness theorem for holomorphic functions on the disk, each difference is zero. This is the angular-limit theorem, not a radial-limit uniqueness assertion or a Hardy-space bound. In particular all the numbers \({\cal A}_j(0)\) are determined by the real data.

## 3. The scalar identity at zero

From (5), \(\tfrac12 K(z)\cdot G_j={\cal A}_j(z)-{\cal F}_j(z,x)\). Substituting all these formal coefficients into the complete kinetic expansion, then setting \(z=0\), kills every gradient–gradient term. Put \(L_j(x)=\tfrac12 K(0)\cdot G_j(0,x)\), each of mean zero, and
\[
 A(\epsilon)=1+m\sum_{j\ge1}{\cal A}_j(0)\epsilon^j.
\]
The formal cell equation at zero is precisely
\[
 \left(1+2\sum_{j\ge1} L_j(x)\epsilon^j\right)^{m/2}
       = A(\epsilon)-m\epsilon V(x).
\]
Invert the formal power, and average (all powers have constant term 1):
\[
 \boxed{\quad\left\langle (A(\epsilon)-m\epsilon V)^{2/m}\right\rangle=1.\quad}
 \tag{7}
\]
Since \(m>1\), the exponent \(2/m\) is a positive noninteger exactly when \(m\ne2\). For each \(j\ge1\), the coefficient of \(\epsilon^j\) on the left of (7) is
\[
 {2/m\choose j}(-m)^j\langle V^j\rangle
   +\text{an expression in the known coefficients of \(A\) and lower moments}.
\]
The displayed binomial coefficient is nonzero, giving every moment by induction. As a normalization check, \({\cal A}_1(0)=\langle V\rangle\) and
\({\cal A}_2(0)=(m-2)\langle(V-\langle V\rangle)^2\rangle/2\).
Compactly supported probability measures are determined by their moments, hence the stated value law is recovered.

In dimension one the positive high-momentum branch is determined already by
\(p(c)=\int (m(c-V))^{1/m}\) for \(c>\max V\); integrating the exact positive-slope cell corrector proves this and its expansion as \(c\to\infty\) recovers every moment. In contrast, at \(m=2\) the angular method's identity (7) is linear and leaves only the mean. The closely related quadratic theorem on projection and cubic moment uses actual resonant slow-cell expansions, not (7).

## Scope and primary comparison

- [Luo–Tran–Yu, *Some inverse problems in periodic homogenization of Hamilton–Jacobi equations* (2015 preprint, 2016 ARMA)](https://arxiv.org/pdf/1505.05943#page=4), Remark 1.1 poses recovery of the value distribution in the discussion of the **quadratic** kinetic Hamiltonian. Theorem 1.3 addresses dimension one for much more general kinetic Hamiltonians. Neither the present all-dimensional nonquadratic result nor the separate quadratic cubic moment result resolves their literal quadratic distribution question.
- [Tran–Yu, *A rigidity result for effective Hamiltonians with 3-mode periodic potentials* (Adv. Math. 2018)](https://arxiv.org/pdf/1707.01804#page=5), Proposition 2.1, is a direct predecessor to the real high-momentum coefficient construction, through fourth order in their finite-mode quadratic setting; their rigidity conclusions concern special Fourier support configurations. The additional mechanism here is the holomorphic continuation in a single momentum angle and the formal scalar identity (7) at a complex isotropic direction.
- [N. Lusin and J. Priwaloff, *Sur l'unicité et la multiplicité des fonctions analytiques*, Ann. Sci. Éc. Norm. Sup. 42 (1925), 143–191](https://www.numdam.org/articles/10.24033/asens.763/), §14: angular boundary uniqueness (zero nontangential limits on a positive-measure set imply identically zero). No assumption on the boundedness of the holomorphic functions \({\cal A}_j\) at the entire boundary is needed.