# Sharp near-ball regularity for the surface-area Busemann–Petty comparison

Research draft, 18 December 2026. Companion to the [near-ball counterexamples](konig-koldobsky-surface-busemann-petty-near-ball-all-sections.md) and the earlier [all-dimensional cylinder construction](konig-koldobsky-surface-busemann-petty-all-dimensions.md). The underlying [König–Koldobsky question](https://arxiv.org/pdf/1806.08659#page=2) concerns origin-symmetric bodies and hyperplane perimeters; the statements below also treat central \(k\)-plane perimeters with \(2\le k<d\).

**Theorem.** In dimension \(d\ge3\), for each \(2\le k\le d-1\), the following hold for the comparison of full surface area by corresponding central \(k\)-section perimeters.
1. For each \(0<\alpha<1\), the comparison holds for all pairs of origin-symmetric convex bodies in a sufficiently small \(C^{k+1,\alpha}\) radial neighborhood of the unit ball. Strict inequality in at least one section implies strict inequality in the full surface area.
2. There are smooth positively curved origin-symmetric counterexamples in every \(C^\beta\) radial neighborhood of the ball, for each \(\beta<k+1\), with strict inequalities in all corresponding sections.
3. If \(k\) is even, there are such counterexamples also in every ordinary \(C^{k+1}\) radial neighborhood. The integer endpoint for odd \(k\) is not settled here.

For hyperplanes \(k=d-1\), the regularity dividing exponent is \(d\), and the critical neighborhood fails for odd ambient \(d\).

## 1. A preconditioned adjoint on Hölder and Zygmund scales

Use the notation of the near-ball proof: \(n=d-1,\ m=k-1,\ s=m/2\), \(F\) the spherical \(k\)-plane averaging transform, \(T_r\) the derivative of normalized section perimeter, and \(w_{n,r}\) the normalized full-area derivative density. Work on the projective sphere for even inputs. Set \(B=(F^*F)^{-1}\) there. The norm identities in harmonic degrees give \(F^\dagger=B F^*\), \((F^\dagger)^*=F B\), and \(A_r^*=T_r^*F B\) for \(A_r=F^\dagger T_r\).

For a smooth function \(b\) on the Grassmannian, the operator \(F^* M_b F\) has order \(-m\). Here is the kernel calculation with the required uniformity in \(b\). Given \(x\), first pick a uniform \(S\ni x\), then pick uniform \(y\in S\cap\mathbb S^{d-1}\). Relative to ambient spherical measure, the angular density gains the factor \((\sin\angle(x,y))^{k-d}\), and at fixed \(x,y\notin\{\pm x\}\) the conditional distribution of \(S\) is uniform among planes containing their span. Thus the kernel is a positive constant times
\[
       (\sin\angle(x,y))^{k-d}
                 \int_{S\supset\operatorname{span}(x,y)} b(S)\,dS .
\]
On the projective sphere it is smooth away from the diagonal. In local exponential coordinates \(y=\exp_x z\), its local form including volume density is \(|z|^{m-n}H(x,\widehat z,|z|)\), where \(H\) is smooth to radius zero: write \(S=\mathbb R x\oplus U\) with \(U\subset T_x\mathbb S^{d-1}\) and \(\widehat z\in U\). Each finite derivative bound of \(H\) is linear in a finite smooth norm of \(b\). Cutting into dyadic annuli in \(z\), scaling and Fourier integration by parts give the symbol estimates of order \(-m\): the annulus at \(2^{-j}\), after \(l\) frequency derivatives, contributes at most \(C_N2^{-j(m+l)}(1+2^{-j}|\xi|)^{-N}\). The same holds after all fixed base derivatives, and the constants use finitely many derivatives of \(b\). The unweighted operator is elliptic, with the frozen isotropic kernel \(c|z|^{m-n}\). Its inverse \(B\) has order \(m\) by the elliptic parametrix and the nonzero eigenvalues on the even harmonics. Consequently
\[
                     S_b=F^*M_b F B
\]
has order zero with finite symbol bounds controlled by finite \(C^N\) norms of \(b\).

We use the usual local Besov–Zygmund norms \(C_*^u=B_{\infty,\infty}^u\) (dyadic supremum norm); \(C_*^{m+\alpha}=C^{m,\alpha}\) for \(0<\alpha<1\), and ordinary \(C^m\) is continuously contained in \(C_*^m\). In particular an order-\(j\) smooth pseudodifferential operator maps \(C_*^u\) to \(C_*^{u-j}\), with norm controlled by finitely many symbol bounds for fixed \(u,j\). To recall the estimate, after local cutoffs a symbol \(p(x,\xi)\) compactly supported in \(x\) has \(x\)-Fourier transform \(\widehat p(\eta,\xi)\) decreasing faster than any polynomial in \(\eta\), with the symbol derivative bounds in \(\xi\). On an input frequency annulus \(2^\ell\) the associated rescaled multipliers have \(L^1\) convolution-kernel norm at most \(C_N(1+|\eta|)^{-N}2^{j\ell}\) by integration by parts in the frequency variable. An output block \(2^h\) after multiplication by \(e^{i x\cdot\eta}\) preserves the multiplier \(L^1\) bound up to an absolute factor; if the two block indices are separated, the supports require \(|\eta|\gtrsim 2^{\max(h,\ell)}\). Integration gives rapid decay in \(|h-\ell|\), and neighboring blocks give \(O(2^{j\ell})\). Taking weighted dyadic suprema proves the mapping estimate. Compact chart changes and smooth errors preserve the bounds. For \(u>0\), \(C_*^u\) is a multiplication algebra; splitting the product series into low–high and comparable blocks gives this directly using geometric summability of the high–high terms. Thus no order-zero boundedness on \(L^\infty\) or on ordinary integer \(C^m\) is assumed.

The matrix-variable Fourier series in the near-ball proof expresses \(T_r=\sum_\nu M_{b_\nu}F M_{a_{\nu,r}}\), with \(b_\nu(S)=\exp(i c\,\nu:M_S)\). Hence on the even sphere
\[
             A_r^*=\sum_\nu M_{\overline{a_{\nu,r}}}\,
                                S_{\overline{b_\nu}}.                     \tag{2}
\]
Because \(r\) is even, the extended matrix weight and its coefficient functions can be taken even in \(x\). For \(u=m\) or \(u=m+\alpha\), on a fixed small neighborhood of \(1\),
\[
   \|a_{\nu,r}-a_{\nu,1}\|_{C_*^u}
        \le C_N(1+|\nu|)^{-N}\|r-1\|_{C^{u+2}}.                          \tag{3}
\]
Here \(C^{u+2}\) is the ordinary integer space when \(u=m\), and Hölder otherwise. Indeed the formula uses the radial second jet and smooth finite-dimensional operations on a bounded jet range, and arbitrarily many matrix-variable derivatives impose no extra sphere derivatives. Integrate by parts in the matrix box with the \(C^{u}\) coefficient norm before embedding into \(C_*^u\). The multiplier norm of \(S_{b_\nu}\) on \(C_*^u\) grows at most as a fixed polynomial in \(|\nu|\), by the finite weighted-normal symbol bounds. Combining (2), (3) and the algebra bound gives
\[
        \|A_r^*-mI\|_{C_*^u\to C_*^u}\le C\|r-1\|_{C^{u+2}},
                 \qquad u=m,\ m+\alpha.                                 \tag{4}
\]
The same expansions agree with the \(L^2\) adjoint and inverse of the near-ball proof, on common domains.

## 2. Comparison above the dividing exponent

For two even profiles \(r_1,r_2\) in a small \(C^{m+2,\alpha}\) ball about 1, use the segment \(r_t=(1-t)r_1+t r_2\). Write \(\overline T=\int_0^1T_{r_t}\,dt\), \(\overline A=F^\dagger\overline T\) and \(\overline w_n=\int_0^1 w_{n,r_t}\,dt\). Equation (4) implies that \(\overline A^*\) is norm-close to \(mI\) on \(C^{m,\alpha}_{\rm even}\). The full weight \(\overline w_n\) is close to the constant \(n\) in that norm, by its explicit second-jet expression. Therefore
\[
      v=(\overline A^*)^{-1}\overline w_n
                         \quad\text{is close to } n/m\text{ in } C^{m,\alpha}.
\]
Set \(p=F Bv\). Since \(B:C^{m,\alpha}\to C^\alpha\), \(B1=1\), and \(F\) is a probability average, \(p\) is uniformly close to \(n/m\), hence strictly positive. The two fundamental-theorem identities for the perimeter maps, and \(\overline T^*p=\overline w_n\), give exactly
\[
 \mathcal S(r_2)-\mathcal S(r_1)
                  =\int_{\operatorname{Gr}(d,k)}
                       p(S)\,[\mathcal P(r_2)(S)-\mathcal P(r_1)(S)]\,dS .
\]
These identities require no extra derivatives: \(C^2\) profiles suffice for the pointwise first variation by differentiation of the radial area element and tangential integration by parts, and the estimates above use only the stated Hölder norms. The displayed equality proves the asserted order and strictness. In particular it is not necessary to assume that the section perimeters are monotone *along* the radial segment.

## 3. Counterexamples below the exponent

In §§2–4 of the near-ball counterexample proof, use \(h_a(\tau)=\delta a^\beta\varphi(\tau/a)\) instead of the \(a^2\) belt, for any fixed \(2\le\beta<k+1\). Its \(C^\beta\) norm is \(O(\delta)\) and its three axial jets have size \(O(\delta a^\beta),O(\delta a^{\beta-1}),O(\delta a^{\beta-2})\). The leading term \(C_\eta(0) h_a''\) still has sign \(+\) in its coefficient, and its pairing with the same nonnegative cap datum after inversion is negative of order \(\eta\delta a^{\beta-k-1}\), by the exact Abel scaling. The remainder in the belt has pointwise size \(O(\delta a^{\beta-1}+\delta^2a^{2\beta-4})\). Its \(L^2\) pairing with the cap inverse is at most \(C(\delta a+\delta^2a^{\beta-2})a^{\beta-k-1}\), by the belt measure \(O(a)\) and (8) of that proof. The extra adjoint inverse error is controlled by \(O(\eta+\delta a^{\beta-2})\) in \(L^2\) operator norm. Choose \(\eta\) small, then \(\delta,a\) small compared with \(\eta\); the negative term dominates all errors and diverges since \(\beta<k+1\). Taking the final radial step sufficiently small retains the chosen \(C^\beta\) neighborhood. Exponents below 2 follow by continuous embedding.

## 4. The critical integer for even \(k\)

Now \(m=k-1\) is odd and \(s=m/2\) is not an integer. Use the same \(q\)-cap \(g_a=a^{-k}\chi(q/a^2)\) and let \(f_*\) be its scaled inverse profile as in the near-ball proof, with the scaling valid for \(|\tau|\le1\) by local Abel uniqueness on every bounded rescaled interval. In the Abel formula (9) of that proof, solving for the profile of the unscaled datum gives \(f_*(\sqrt Q)=c\sqrt Q\, D^s[Q^{s-1/2}\chi(Q)]\), with \(D^s\) the inverse of the Riemann–Liouville integral of order \(s\), and \(c>0\). For \(Q>2\), choosing an integer \(J>s\) and differentiating the integral of order \(J-s\) exactly \(J\) times yields
\[
 D^s[Q^{s-1/2}\chi(Q)]
    =\frac{1}{\Gamma(-s)}
           \int_0^1 (Q-v)^{-s-1}v^{s-1/2}\chi(v)\,dv .
\]
Consequently \(f_*(t)=c_s|t|^{-k}(1+O(t^{-2}))\) at infinity, with \(c_s\ne0\). This nonzero tail uses that \(s\) is not an integer.

Fix a small radius \(\varepsilon>0\) and an even cut-off \(\zeta(\tau/\varepsilon)\) equal to one for \(|\tau|\le\varepsilon/2\) and supported in \(|\tau|<\varepsilon\). Choose a smooth even function \(\vartheta\) on the real line equal to \(|t|^{m+2}\) for \(|t|\ge2\). Use the belt perturbation
\[
             h_a(\tau)=-\operatorname{sgn}(c_s)\,
                  \delta\,\zeta(\tau/\varepsilon)a^{m+2}\vartheta(\tau/a).
\]
It has \(\|h_a\|_{C^{m+2}}\le C\delta\), \(\|h_a\|_{C^{m+1}}\le C\delta\varepsilon\) for \(a\ll\varepsilon\). On \(2a<|\tau|<\varepsilon/2\), its second derivative is the chosen sign times \(\delta(m+2)(m+1)|\tau|^m\). The cap inverse is \(a^{-k}f_*(\tau/a)\), so the product on \(R a<|\tau|<\varepsilon/2\), for any fixed large \(R\), is a negative constant times \(\delta/|\tau|\), up to relative \(O((a/\tau)^2)\). The axial sphere density is smooth and positive at zero. The innermost belt contributes only \(O(\delta)\) (bounded scaled profile), and the outer cutoff region contributes \(O_\varepsilon(\delta)\) by the stated tail. Thus
\[
                  \langle h_a'',F^\dagger g_a\rangle
                   =-c_1\delta\log(1/a)+O_\varepsilon(\delta),
                                \qquad c_1>0.                           \tag{5}
\]

We must control the inverse error at logarithmic, not power, scale. As in §§2–4 of the near-ball proof, take \(r_0=1+\eta\tau^2\), \(r=r_0+h_a\), \(v_r=(A_r^*)^{-1}w_{n,r}\) and \(v_0=(A_{r_0}^*)^{-1}w_{n,r_0}\). Taylor expansion in the three axial jets and multiplication in ordinary \(C^m\) give
\[
 \|\mathcal R_{h_a}-C_\eta(0)h_a''\|_{C^m}
                        \le C\delta(\varepsilon+\delta).
\]
Indeed the coefficient \(C_\eta(\tau)-C_\eta(0)\) is \(O(\varepsilon)\) on the support; each derivative falling on that coefficient only multiplies a derivative of \(h_a\) of order at most \(m+1\), uniformly \(O(\delta\varepsilon)\). Lower jets satisfy the same bound; the quadratic Taylor error is \(O(\delta^2)\) in \(C^m\), since all the jets in the Taylor formula have bounded \(C^m\) norms. By (4), \(v_r-v_0=(A_r^*)^{-1}\mathcal R_{h_a}\) therefore equals \(C_\eta(0)h_a''/m+E_a\), with
\[
           \|E_a\|_{C_*^m}
               \le C\delta[\,\varepsilon+\delta+
                                    (\eta+\delta)(\eta+\varepsilon+\delta)\,].   \tag{6}
\]
Here \(C_\eta(0)\) is the same positive coefficient \(2(n-m)\eta/(n+2)+O(\eta^2)\).

For any smooth \(E\) on the projective sphere, the required dual estimate is
\[
         |\langle E,F^\dagger g_a\rangle|
            \le C(1+\log(1/a))\,\|E\|_{C_*^m}.                           \tag{7}
\]
To see this, pair \(BE\in C_*^0\) against \(F^*g_a\). The latter is nonnegative with bounded \(L^1\) norm, and any fixed derivative norm of order \(l\) is \(O_l(a^{-k-l})\) by rotation intertwining and the \(L^\infty\)-contraction of probability averaging. In compact charts, each dyadic block of the test is bounded in \(L^1\) by a fixed constant, by the uniform \(L^1\) kernel estimate. At block \(j\) it is also bounded by \(C_l 2^{-jl}a^{-k-l}\) for any positive even \(l\), applying the localized inverse of the corresponding elliptic derivative multiplier on the annulus. Pairing the blocks against adjacent (slightly enlarged) blocks of \(BE\) yields (7): there are \(O(\log(1/a))\) low blocks and the rest form a geometric tail. Smooth chart cutoffs and the volume density preserve these bounds.

Choose \(\eta>0\) small, then \(\varepsilon,\delta\) small compared with \(\eta\). By (6)–(7) the error is a sufficiently small multiple of \(\eta\delta\log(1/a)\), while (5) supplies a negative term of that order. The contribution of \(v_0\) paired with \(F^\dagger(g_a+1)\) stays bounded, since it equals the integral of the fixed smooth \(p_0\) against nonnegative data of bounded mass. Let \(a\downarrow0\). The resulting derivative of full area is negative for the smooth direction \(f=A_r^{-1}F^\dagger(g_a+1)\), while its section derivative is \(g_a+1\ge1\) by the invariant range argument. As in the near-ball proof, a sufficiently small positive step along this direction gives strict finite inequalities, with both radii in an arbitrarily small ordinary \(C^{m+2}=C^{k+1}\) neighborhood. This proves the endpoint assertion for even \(k\).
