# The exact nonlinear local-minimization threshold for finite Blaschke products

Research proof, 17 December 2026. The endpoint calculation and nonlinear transfer have been independently checked. All circle and area measures below are normalized. For \(p>1\) set
\[
E_p(u)=\iint_{\mathbb T^2}\frac{|u(z)-u(w)|^p}{|z-w|^2}\,|dz|\,|dw|.
\]
A finite Blaschke product is regarded as its boundary-value map. Let \(B\) have positive degree \(d\). There is an \(L^\infty\) neighborhood of \(B\), among circle-valued maps of finite \(E_p\), in which \(B\) minimizes \(E_p\) if and only if \(1<p\le8\). For \(4<p<8\) the gap bounds a positive constant times the squared \(L^2\) distance to a fixed compact nearby family of degree-\(d\) Blaschke products; at \(p=8\) it bounds the fourth power of the distance. Thus equality locally consists exactly of Blaschke products, and the critical exponent is also included. The Hessian at \(p=8\) has real nullity \(2d+3\), exactly two greater than the Blaschke family dimension. Conjugation gives the negative-degree counterpart.

## 1. Scope and prior

Brezis asks about the **global** fixed-degree minimizers in [Favorite Open Problems §5.4](https://ems.press/content/serial-article-files/40170); the problem is also in the Brezis–Mironescu [2021 book](https://doi.org/10.1007/978-1-0716-1512-6). Martino, Mazowiecka and Schikorra [arXiv:2606.15713](https://arxiv.org/abs/2606.15713), Theorem 1.3, state the global classification as finite Blaschke products for \(1<p\le4\) and provide the Fourier-defect identity in Proposition 4.1. Their [companion](https://arxiv.org/abs/2606.15644), Theorems 1.1–1.2 and Lemma 5.8, gives identity instability for \(p>8\), nonlinear identity local minimization in the energy topology for \(1<p<3\), and positivity of the identity Hessian off the Möbius tangent for \(1<p<8\). Use their quadratic result as input below. The new conclusions concern actual \(L^\infty\) local minimality throughout \(4<p\le8\), in every degree at every finite Blaschke product, including the nonlinear degeneracy at 8. This does **not** solve any of the remaining global minimization questions for \(p>4\), nor claim local minimality in the weaker critical Sobolev topology for \(p>4\). The \(p>8\) extension to products follows directly from composing the known degree-one competitors. The \(p=2\) kernel is already in [Deng–Sun–Wei](https://doi.org/10.1016/j.aim.2023.108979). Searches for the fractional all-degree Hessian, the Brezis \(1/8\) endpoint, and the nonlinear Blaschke local statement found no exact prior.

## 2. Hessian and coercivity at arbitrary finite products

Work first with smooth maps and \(p>3\). Write \(F_p(t)=(2-2\cos t)^{p/2}=2\sum_{j\ge1}\gamma_j(1-\cos jt)\), with \(\gamma_j=-\widehat F_p(j)\). The elementary gamma formula (also [arXiv:2606.15713](https://arxiv.org/pdf/2606.15713), Proposition 2.14) gives \(\gamma_j=O_p(j^{-p-1})\) when the series is infinite. Set
\[
D(v)=\sum_{n<0}|n||\widehat v(n)|^2,\quad
a_j=j^2\gamma_j,\qquad
\beta_m=[x^m]\frac{\sum_{j\ge1}a_jx^j}{(1-x)^2}.
\]
The normalized \(E_2(v)=\sum |n||\widehat v(n)|^2\) for any scalar function, as follows by testing \(z^n\) and integrating the Fejér kernel. For circle-valued \(u\) of degree \(d\), its \(j\)th power has degree \(jd=\sum_n n|\widehat {u^j}(n)|^2\). Thus
\[
E_p(u)=\sum_{j\ge1}\gamma_j E_2(u^j)=d E_p(z)+2\sum_{j\ge1}\gamma_j D(u^j).
\tag{1}
\]
Interchange in the first equality is justified by \(|u(z)^j-u(w)^j|\le j|u(z)-u(w)|\) and \(\sum j^2|\gamma_j|<\infty\). For \(u=B e^{i\tau h}\), \(h\) real, write \(h_+(z)=\sum_{n\ge1}\widehat h(n)z^n\), \(v=h_+'\). Multiplication by any analytic inner function \(A\) acts on the conjugated negative coefficients through the backward Toeplitz operator: the conjugate of the coefficient at \(-n\) of \(Ah\) is \(\sum_{\ell\ge0}\overline {A_\ell}\widehat h(n+\ell)\) for \(n\ge1\). Under \(h_+\mapsto h_+'\) this is exactly the adjoint of multiplication by \(A\) on the normalized Bergman space \(A^2\), because the Bergman squared monomial norm at exponent \(n-1\) is \(1/n\). In particular
\[
D(B^jh)=\|M_B^{*j}v\|_{A^2}^2,\qquad
\mathcal H_{p,B}(h):=\left.\frac{d^2}{d\tau^2} E_p(Be^{i\tau h})\right|_0
=4\sum_{j\ge1}a_j\|M_B^{*j}v\|_{A^2}^2 .
\tag{2}
\]
To interchange the second-order coefficient in (1), the same Toeplitz formula for general scalar inputs gives \(D(B^jg)\le D(g)\) by the Bergman contraction; thus \(D(B^j(e^{ij\tau h}-1))/\tau^2\le j^2 E_2(h)\). Termwise first variation is zero and termwise second coefficient follows from smooth differentiation, with the displayed summable majorant.

Let
\[
x=B(z)\overline{B(w)},\quad K_B(z,w)=\frac{1-x}{1-z\bar w}.
\]
Since \(M_B\) is an isometry on \(H^2\), \(K_B\) is the kernel of \(H^2\ominus BH^2\), denoted by \(\mathscr K_B\). If \(B=e^{i\theta}P/Q\) with \(P=z^d\overline{Q(1/\bar z)}\) and \(Q(0)=1\) zero-free in the closed disk, then
\(\mathscr K_B=\{P_0/Q:\deg P_0<d\}\). For example this follows by induction from \(\mathscr K_{uv}=\mathscr K_u\oplus u\mathscr K_v\) and the one-zero evaluation kernel. The Bergman kernel of the operator in (2) divided by 4, namely \(\sum_j a_j M_B^j M_B^{*j}\), is
\[
\frac{\sum_j a_j x^j}{(1-z\bar w)^2}=K_B(z,w)^2\sum_{m\ge0}\beta_m x^m .
\tag{3}
\]
This follows by applying \(M_B^{*j}\) to a Bergman kernel vector. The scalar \(\beta_m\), at \(B=z\), is the diagonal coefficient on \(z^m\) up to a positive norm factor, so [arXiv:2606.15644](https://arxiv.org/pdf/2606.15644), Lemma 5.8, gives \(\beta_m>0\) for \(m\ge1\) when \(3<p<8\) (\(\beta_0=0\)). Their positivity is uniform in \(m\): since \(\sum_j a_j=0\) by \(F_p''(0)=0\), \(\beta_m\to-\sum j a_j\). With \(g(t)=2-2\cos t\), the limit equals \(\int F_p''(t)/g(t)\,dt/(2\pi)>0\), by \(\int (1-\cos jt)/g(t)\,dt/(2\pi)=j/2\), and integration by parts gives \((p/2)\int g^{p/2-3}(g')^2\,dt/(2\pi)>0\). The boundary term vanishes since \(p>3\), and the convergence uses \(\sum j|a_j|<\infty\).

Take an \(H^2\)-orthonormal basis \(q_\alpha\) of \(\mathscr K_B\). For \(3<p<8\), (3) is bounded below and above in kernel order by positive constants times
\[
K_B^2\,\frac{x}{1-x}
=\sum_\alpha\frac{(Bq_\alpha)(z)\overline{(Bq_\alpha)(w)}}{1-z\bar w}.
\tag{4}
\]
Indeed the difference in each direction is a nonnegative sum of positive kernels \(K_B^2 x^m\), with convergence inside the disk. Kernel ordering implies ordering of bounded Bergman operators by testing linear combinations of Bergman kernel vectors, which are dense; the right hand side is bounded as verified next. For any \(a\in H^2\), \(\langle h_+',a\rangle_{A^2}=\langle h_+/z,a\rangle_{H^2}\). Thus the form in (4) is \(\sum_\alpha\|M^{*H^2}_{Bq_\alpha}(h_+/z)\|^2\). It is bounded above by a finite constant times \(\|h_+/z\|_{H^2}^2\) since all \(q_\alpha\) are smooth bounded rational functions. Take \(q_1\) proportional to \(1/Q\); its multiplication operator is invertible on \(H^2\). The term \(\alpha=1\) bounds a positive constant times \(\|P_{BH^2}(h_+/z)\|^2\) from below. Consequently the real phase kernel is
\[
\mathscr T_B=\{h:h_+/z\in \mathscr K_B\}
\tag{5}
\]
(including the arbitrary real constant), with a positive \(L^2\) gap off this kernel. It is the Blaschke tangent: on \(\mathbb T\) the phase is \(\theta+dt-2\arg Q(e^{it})\), and variations of the \(d\) complex coefficients of \(Q\) and of \(\theta\) give exactly (5). This chart also works at repeated zeros.

At \(p=8\), \((\gamma_1,\gamma_2,\gamma_3,\gamma_4)=(56,-28,8,-1)\), and \(\sum\beta_mx^m=56x+16x^3/(1-x)\). Therefore the two positive kernels in (3) are \(56xK_B^2\) and \(16x^3K_B^2/(1-x)\). By (4) with \(B^3q_\alpha\) in place of \(Bq_\alpha\), the second form bounds the Hardy projection onto \(B^3H^2\). The first form has finitely many square measurements against \(Bq_\alpha q_\eta\), whose span is \(B\mathscr P_B\), with
\[
\mathscr P_B=\{P_0/Q^2:\deg P_0\le 2d-2\}.
\]
These measurements on \(h_+/z\) are in the Hardy pairing by the preceding coefficient identity. The complex kernel is \((B\mathscr P_B+B^3H^2)^\perp\). The projection of \(B\mathscr P_B\) into \(H^2/B^3H^2\) is injective: if \(BP_0/Q^2\in B^3H^2\), \(P_0\) must vanish at the \(d\) zeros of \(B\) with twice their multiplicities, impossible by degree unless \(P_0=0\). The complex codimension of the sum is therefore \(3d-(2d-1)=d+1\), giving real phase nullity \(2d+3\). There is again an \(L^2\) gap off the kernel: split \(h_+/z\) into its projection to \(B^3H^2\) and its finite-dimensional orthogonal complement; the finite measurements control distance in the latter complement modulo their kernel after subtracting the first projection. All gap constants are uniform on a sufficiently small compact parameter neighborhood of each fixed \(B\). For (4) this follows directly from the explicit \(1/Q\); at the endpoint the finite measurements on \(\mathscr K_{B^3}\) are a smoothly parameterized matrix of constant rank \(2d-1\). The same gaps hold on the orthogonal complements in any locally uniformly equivalent weighted \(L^2\) metric.

## 3. A one-sided nonlinear estimate in the uniform topology

For smooth real \(k,r\), differentiate in phase; the Hessian at \(Be^{ik}\) on \(r\) is the integral of
\[
F_p''(\arg B(z)-\arg B(w)+k(z)-k(w))\,\frac{(r(z)-r(w))^2}{|z-w|^2}.
\]
The phase difference of \(B\) has a representative of absolute size at most \(C_B\rho\), where \(\rho\in[0,\pi]\) is the short angular distance between \(z,w\). If \(\|k\|_\infty\le\epsilon\) and \(\rho\le\epsilon\), both arguments are near \(0\bmod 2\pi\), where \(F_p''\ge0\), and the loss relative to the value for \(k=0\) is at most \(C_B\rho^{p-2}\). If \(\rho\ge\epsilon\), the loss is at most \(C_B\epsilon\rho^{p-3}\) by the mean value theorem and \(|F_p'''(t)|\le C_p\operatorname{dist}(t,2\pi\mathbb Z)^{p-3}\). After division by \(|z-w|^2\asymp\rho^2\), these loss bounds have total \(L^1\) norm \(o(1)\) as \(\epsilon\downarrow0\) when \(p>3\). Since \(\iint L(\rho)(r(z)-r(w))^2\le4\|L\|_1\|r\|_2^2\), the Hessian satisfies the **lower** estimate
\[
\mathcal H_{p,Be^{ik}}(r)\ \ge\ \mathcal H_{p,B}(r)-o(1)\|r\|_2^2
\tag{6}
\]
uniformly even for highly oscillatory smooth \(k\). Constants are uniform for \(B\) in a small compact chart. Ordinary Taylor's formula with integral remainder, keeping (6) along the full short phase segment, is valid for smooth functions and gives the lower estimates below.

## 4. Endpoint quartic in degree one

Using a domain disk automorphism near the identity and a target rotation, put any uniformly nearby smooth degree-one \(u\) in the form \(z e^{ih}\), \(h\) uniformly small and \(L^2\)-orthogonal to \(1,\cos t,\sin t\). This is an ordinary 3-variable implicit function theorem: the derivatives of the phase induced by the two disk automorphism coordinates and rotation span these three modes. For uniform control on the data, write the transformed phase as \(\arg(m(z)/z)+h_{\rm old}(m(z))+\theta\); in each of the three moments change variables \(m(z)\) in the second term, so the coefficient derivatives hit smooth test weights rather than \(h_{\rm old}\). The parameter transformation and its \(L^2\) Jacobian are uniformly bounded. Disk automorphisms preserve \(E_p\) by chord/Jacobian cancellation. Likewise conjugating a simultaneous domain rotation by a target rotation preserves energy and rotates the third mode, so write
\[
h(t)=a\cos3t+r(t),\qquad r\perp 1,\cos t,\sin t,\cos3t,\sin3t .
\]
For \(3<p<8\) the quadratic gap (2)–(5) and (6) already give a local squared gap. For \(p=8\), use \(G=F_8=g^4\). With \(X=3t+3s/2\), increments at \(t,t+s\) of \(\cos3t\) and \(\sin6t\) are
\[
A=-2\sin(3s/2)\sin X,\qquad C=2\sin(3s)\cos(2X).
\]
Averaging over \(t\), \(\mathbb E C^2=2\sin^2(3s)\), \(\mathbb E A^2C=-2\sin^2(3s/2)\sin(3s)\), and \(\mathbb E A^4=6\sin^4(3s/2)\). The quadratic pure-third term vanishes by (3), and there is no pure cubic term. The order-four coefficient for \(z e^{i(a\cos3t+b a^2\sin6t)}\) is therefore
\[
C_4(b)=b^2\int \frac{G''\,\sin^2(3s)}{g}
 -b\int\frac{G'''\,\sin^2(3s/2)\sin(3s)}g
 +\tfrac14\int\frac{G^{(4)}\,\sin^4(3s/2)}g
=8b^2+32b+\tfrac{79}{2}.
\tag{7}
\]
Here the integrals in \(s\) are normalized. For a finite exact check write \(z=e^{is}\), \(g=2-z-z^{-1}\), \(G=\sum_{k=-4}^4 (-1)^k\binom8{4+k}z^k\), and \(S_j=(2-z^j-z^{-j})/g=\sum_{|k|<j}(j-|k|)z^k\). The three constant terms of \(G'' S_6\), \((G'''/i)S_3(z^3-z^{-3})\), and \(G^{(4)}gS_3^2\) are respectively \(32,-256,2528\); multiply by \(1/4,-1/8,1/64\). Derivatives multiply the coefficient of \(z^k\) by the appropriate power of \(ik\). This proves \(C_4(b)=8(b+2)^2+15/2\).

For full perturbations write \(r=b_0\sin6t+r_0\), \(r_0\perp\sin6t\). Put \(F_a(z)=z e^{ia\cos3t}\). Equation (7) gives \(E_8(F_a)=E_8(z)+\frac{79}{2}a^4+O(|a|^5)\). Its first phase variation on \(r\) is \(32a^2b_0+O(|a|^3\|r\|_2)\). Indeed the order-zero and order-one terms vanish by criticality and the Hessian kernel. The quadratic term contains \((\Delta\cos3t)^2\Delta r\), so average in \(t\) kills all frequencies except 6 (the constant drops from the increment), and the cosine-6 term averages to zero by the sine/cosine formulas above. Its sine-6 coefficient is the middle coefficient in (7). The Taylor error is bounded on \(L^2\) as stated: in the kernel for the first variation the third power of \(|\Delta\cos3t|\) is \(O(\rho^3)\), the derivatives of \(G\) are bounded, and \(|z-w|^{-2}=O(\rho^{-2})\). By (2)–(3) the half Hessian at \(z\) on \(r\) is at least \(8b_0^2+c\|r_0\|_2^2\). Taylor from \(F_a\) with (6) then gives
\[
E_8(ze^{i(a\cos3t+r)})-E_8(z)
\ge \tfrac{15}{2}a^4+8(b_0+2a^2)^2+c\|r_0\|_2^2
-O(|a|^5+|a|^3\|r\|_2)-o(1)\|r\|_2^2 .
\]
Since \(\|r\|_2^2\le C(\|r+2a^2\sin6t\|_2^2+a^4)\), the errors absorb for a sufficiently small uniform neighborhood. This bounds below a positive constant times \(a^4+\|r+2a^2\sin6t\|_2^2\), and hence times \(\|h\|_2^4\). In the unnormalized coordinates this means the fourth power of distance to the gauge's nearby degree-one Blaschke product. In particular the fourth-order Hessian correction is essential; linear semidefiniteness alone would not prove local minimization.

## 5. Fiber-trace reduction to all degrees

For any finite \(B\) let \(C_B f=f\circ B\), \(\operatorname{Tr}_B h(w)=\sum_{B(z)=w}h(z)\) on the boundary, and \(\Pi_B=d^{-1}\operatorname{Tr}_B\). Harmonic extension and conformal change of variables give, for scalar smooth \(f,g\),
\[
\langle C_B f,g\rangle_{\dot H^{1/2}}=\langle f,\operatorname{Tr}_B g\rangle_{\dot H^{1/2}} .
\tag{8}
\]
Indeed extend \(f,g\) harmonically into the disk. The extension of \(C_Bf\) is the first extension composed with \(B\). The sum of the second extension over local inverse sheets is harmonic away from the finite branch values, and extends harmonically across each by bounded removability; its boundary values give \(\operatorname{Tr}_Bg\). Conformal invariance sheet by sheet proves the bilinear Dirichlet-energy equality, with the Dirichlet/Hardy normalization cancelling on both sides. By (1), or the first sum in (1) without using degree, this gives
\[
E_p(F\circ B)=d E_p(F),\qquad
DE_p(F\circ B)[r]=d\,DE_p(F)[\Pi_Br],
\tag{9}
\]
where derivatives are in phase. For the latter, the derivative of the \(j\)th power in the first sum is \(ijr(F^j\circ B)\); trace commutes with multiplying by \(F^j\circ B\), giving the formula. For termwise first differentiation, \(\|F^j\circ B\|_{\dot H^{1/2}}\le j\|F\circ B\|_{\dot H^{1/2}}\) and \(\|r(F^j\circ B)\|_{\dot H^{1/2}}\le Cj\) follow by chord and product estimates. This gives the summable majorant \(Cj^3|\gamma_j|\), valid uniformly along a small smooth phase segment.

The projection \(C_B\Pi_B\) is orthogonal on real \(L^2\) with weight \(|B'|\), by change of variables on the boundary; \(\Pi_B\) is uniformly bounded in the sup norm. By differentiating (9) in a composition direction, the Hessian at \(B\) is block diagonal for the phase decomposition \(\operatorname{im} C_B\oplus\ker\Pi_B\), and on the first block it equals \(d\) times the identity Hessian. In particular apply this at \(p=4\), using (5): the Blaschke tangent splits as
\[
\mathscr T_B=C_B\mathscr T_z\oplus(\mathscr T_B\cap\ker\Pi_B).
\tag{10}
\]
For this assertion the composition tangent is contained in the Blaschke tangent since composing \(B\) with a Möbius product of degree one varies it within that family. The projection of the tangent lies there as well by the Hessian block and its kernel at \(p=4\). At \(p=8\) the two lifted modes \(C_B\cos3t,C_B\sin3t\) are in the full Hessian kernel by (9) and the Hessian block, and are independent modulo \(\mathscr T_B\) by (10). The dimension computed in §2 proves that the kernel is exactly their sum with \(\mathscr T_B\). Thus in the fiber-zero space the only kernel, for every \(4<p\le8\), is \(\mathscr T_B\cap\ker\Pi_B\).

Here are the exact modulation details. Vary \(B'\) in a chart slice through \(B\) tangent to \(\mathscr T_B\cap\ker\Pi_B\), which has real dimension \(2d-2\). At \(B'\) take a smooth basis \(\phi_i(B')\) of \(\mathscr T_{B'}\cap\ker\Pi_{B'}\). This can be obtained from smooth finite-dimensional tangent coordinate bases and the smooth constant-rank map \(\Pi_{B'}\) on them (the range has dimension 3 by (10)). Smoothness follows from smooth local inverse branches on the boundary and symmetry of the sum. Write \(h_{B'}=\arg(u/B')\) using the small principal branch. Impose \(\langle h_{B'},\phi_i(B')\rangle_{|B'|}=0\). Derivatives in the slice at \(u=B,B'=B\) give the negative Gram matrix of a tangent basis, invertible. Therefore for uniformly close \(u\) such a \(B'\) exists nearby. The implicit function theorem applies with the original phase \(\arg(u/B)\) as a uniform-norm parameter, because in these moment conditions \(h_{B'}=\arg(u/B)-\arg(B'/B)\) and the smooth weights avoid differentiation of the input.

Set \(g_0=\Pi_{B'}h_{B'}\) and \(r=h_{B'}-C_{B'}g_0\). Then \(r\in\ker\Pi_{B'}\) and \(r\) is weighted-orthogonal to the fiber-zero tangent by the chosen equations, and to all compositions by the projection. Thus (2)–(5), (10) and the endpoint kernel description give \(\mathcal H_{p,B'}(r)\ge c_B\|r\|_2^2\). For \(F(z)=z e^{ig_0(z)}\), formula (9) gives \(DE_p(F\circ B')[r]=0\), and (6) gives a positive uniform lower Hessian bound on \(r\) along the short segment from \(F\circ B'\) to \(u\). We conclude
\[
E_p(u)\ge dE_p(F)+c_B'\|r\|_2^2.
\tag{11}
\]
Apply §4 to the degree-one \(F\). If its gauge there gives a nearby degree-one Blaschke product \(B_1\), then \(B_1\circ B'\) is of degree \(d\). The \(L^2\) discrepancy of \(u\) to \(B_1\circ B'\) is bounded by \(C(\|r\|_2+\|F-B_1\|_2)\): the composition \(L^2\) norm has uniformly bounded Jacobian factors for \(B'\) near \(B\). All products \(B_1\circ B'\) so obtained lie in a fixed compact degree-\(d\) parameter neighborhood. The square in (11) thus gives the local gap with exponent 2 for \(4<p<8\); combined with the quartic bound of §4 it gives the gap with exponent 4 for \(p=8\).

Finally the proof with smooth competitors passes to uniformly near finite-energy maps. The bounded phase \(h=\arg(u/B)\) is in \(W^{1/p,p}\) by the Lipschitz chart and multiplication with the smooth \(B\). Mollify this real phase without increasing its uniform bound. The maps \(Be^{ih_j}\) converge in \(W^{1/p,p}\) and \(L^2\). For completeness the composition assertion follows from writing \(e^{ih_j}-e^{ih}=(h_j-h)G_j\): \(G_j\) is uniformly bounded and its increments are bounded by \(C(|\Delta h_j|+|\Delta h|)\), and the terms involving the fixed \(\Delta h\) converge by dominated convergence along an almost-everywhere convergent subsequence; the other terms are bounded by \(C[h_j-h]_{W^{1/p,p}}\). The local gap is stated using distance to the fixed compact family and therefore passes to the limit, including its equality implication. The same nearby product phase chart ensures degree \(d\) (the explicit smooth approximants all have degree \(d\)).

For \(p>8\), the known identity competitor can be taken as \(ze^{ia\cos3t}\) with \(a\to0\) by [arXiv:2606.15644](https://arxiv.org/pdf/2606.15644), Lemma 3.1, or by (3), since \(\beta_2=2\gamma_1+4\gamma_2=2\gamma_1(8-p)/(p+4)<0\) from the gamma ratio. Compose it with \(B\) and use (9), giving instability in any smooth neighborhood. For \(1<p\le4\) the cited global result applies. This completes the local classification.
