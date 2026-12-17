# A quartic hot-spot profile in collapsing one-dimensional fibers

Research manuscript. The proof passed an independent adversarial audit; literature priority remains provisional. This is a local thin-domain obstruction/criterion, not a resolution of the three-dimensional convex hot-spots conjecture or a counterexample to it.

Let \(\Omega\subset\mathbb R^n\) be a bounded connected Lipschitz domain. Let \(w\) be smooth in a neighborhood of \(\overline\Omega\) and strictly positive there. Write
\[
  \Omega_\epsilon=\{(x,z):x\in\Omega,\ -\epsilon w(x)<z<\epsilon w(x)\}.
\]
Suppose the first positive weighted Neumann eigenvalue \(\lambda\) of \(-w^{-1}\operatorname{div}(w\nabla)\) on \(\Omega\) is simple, and the associated real eigenfunction \(u\) has a nondegenerate local maximum at \(x_0\in\Omega\). Normalize \(\int_{\Omega\times(-1,1)}wu^2=1\). Define
\[
        T=\operatorname{tr}\big(D^2w(x_0)D^2u(x_0)\big).
\]

**Theorem.** For all small \(\epsilon>0\), take a normalized first positive Neumann eigenfunction of \(\Omega_\epsilon\), pull it back under \(z=\epsilon w(x)y\), normalize the pullback by \(\int_{\Omega\times(-1,1)} wv_\epsilon^2=1\), and choose its sign to converge to \(u\). For each \(s\in[0,1]\), let \(M_\epsilon(s)\) be its maximum over \(y=s\) and a fixed sufficiently small closed ball about \(x_0\), contained in \(\Omega\). The maximizer in that ball is unique and lies in its interior, and
\[
    M_\epsilon(s)-M_\epsilon(0)
       =\epsilon^4\,\frac{w(x_0)^3 T}{12}(2s^2-s^4)
          +o_{C^2([0,1])}(\epsilon^4).                            \tag{1}
\]
If \(T>0\), the profile is strictly increasing on \((0,1)\) for small \(\epsilon\), and there is no interior local maximum in this neighborhood of the weighted hot spot. If \(T<0\), it is strictly decreasing, giving a strict local maximum at the midpoint of the fiber over the unique tangential maximizing base position at \(s=0\). For a convex base and concave \(w\), the thin domain is convex and only \(T\ge0\) is possible. In particular any strictly concave thickness Hessian at a nondegenerate weighted interior maximum gives \(T>0\), preventing the direct thin-fiber transfer of that interior maximum. An analogous result for minima follows by sign reversal.

These assertions do not assume there exists a weighted first eigenfunction with such a maximum when \(w\) is concave. They make no assertion about locations remote from \(x_0\), the case \(T=0\), degenerate base maxima, or large/finite thickness. The local calculation also works for a normalized bounded-eigenvalue branch known to converge to a weighted eigenfunction; for the first simple weighted eigenvalue the convergence needed here follows below.

## 1. Convergence and uniform local regularity on the fixed product

Write \(v=v_\epsilon(x,y)\) for the pulled-back eigenfunction, \(\lambda_\epsilon\) for its eigenvalue, \(a=\nabla\log w\), and
\[
             D_i=\partial_{x_i}-a_i y\partial_y .
\]
On \(D=\Omega\times(-1,1)\) its weak problem has mass \(\int_D w v\phi\) and energy
\[
   \mathcal A_\epsilon(v,\phi)=\int_D
       \left[w\sum_i(D_i v)(D_i\phi)+\epsilon^{-2}w^{-1}v_y\phi_y\right].        \tag{2}
\]
The Jacobian's common factor \(\epsilon\) cancels. Normalize \(\int_D wv^2=1\), \(\int_D wv=0\). The weighted eigenfunction \(u\) extended constantly in \(y\) is a test in the first Rayleigh quotient, hence \(\lambda_\epsilon\le\lambda\). Uniformly for \(0<\epsilon\le1\), the energy plus the weighted \(L^2\) norm is equivalent to the square norm of \((v,\nabla_xv,\epsilon^{-1}v_y)\) in \(L^2(D)\), by the bounds on \(w,w^{-1},a\) and \(|y|\le1\). The reflection \(y\mapsto-y\) preserves the forms. An odd function has quotient \(\ge c\epsilon^{-2}\) by the interval Poincaré inequality on each fiber, so the odd part of any bounded-eigenvalue eigenfunction on this family is zero for small \(\epsilon\).

By the energy bound and Rellich compactness on the bounded Lipschitz product, every sequence of first eigenfunctions has a subsequence converging strongly in \(L^2(D)\), weakly in \(H^1(D)\), to a nonzero \(y\)-independent \(u_0\) of weighted mean zero, and \(\lambda_\epsilon\) converging to some \(\lambda_0\le\lambda\). Testing (2) against arbitrary functions independent of \(y\) gives the weighted equation for \(u_0\): the terms involving \(v_y\) outside the transverse term vanish in \(L^2\), and that transverse term is absent in these tests. The weighted Rayleigh minimum forces \(\lambda_0=\lambda\). Simplicity and the sign convention \(\int_D wv u\ge0\) force \(u_0=u\), giving convergence for the full selected family.

Here is the local regularity needed to expand, including at the entire closed rescaled fiber. For every compact base subregion \(K\Subset\Omega\) and fixed integer \(r\), the weighted energy bound is uniform for all tangential derivatives \(\partial_x^\alpha v\), \(|\alpha|\le r\), on \(K\times(-1,1)\). To justify this, write the principal form in (2) in the scaled gradient \(\mathbb D_\epsilon=(\nabla_x,\epsilon^{-1}\partial_y)\); its coefficient matrix and all its tangential derivatives are uniformly bounded on the product, and ellipticity in this gradient is uniform by the preceding equivalence. After taking tangential difference quotients, the differentiated weak equation has lower-order form sources \((\partial_x^\beta M_\epsilon)\mathbb D_\epsilon\partial_x^{\alpha-\beta}v\) with \(\beta>0\), along with derivatives of the bounded mass term. Test with the quotient times a squared inner base cutoff supported on a slightly larger base subregion. Coercivity and Cauchy–Schwarz bound its local energy by the energies of strictly lower tangential derivatives there and by its \(L^2\) norm. The latter is already bounded by the previous-order energy, which includes one further tangential derivative. This difference-quotient estimate is uniform as the step tends to zero and gives the result inductively on nested base subregions. No cutoff or extension is made in \(y\); weak tests may touch its endpoints, so no additional endpoint boundary term is introduced.

Taking sufficiently many such derivatives and using vector-valued Sobolev embedding in \(x\) on smaller subregions gives, for every fixed \(r\),
\[
  \sup_{x\in K}\|\partial_x^{\le r}v(x,\cdot)\|_{H^1(-1,1)}=O_r(1),
  \qquad
  \sup_{x\in K}\|\partial_x^{\le r}v_y(x,\cdot)\|_{L^2(-1,1)}=O_r(\epsilon).
\]
In particular the first family is uniformly bounded in the fiber sup norm. Set \(L_\epsilon=-\Delta_x-\lambda_\epsilon\). The strong equation, initially distributional, is \(v_{yy}=\epsilon^2 w^2(-\sum_i D_i^2-\lambda_\epsilon)v\). Isolating \(v_{yy}\) gives
\[
  (1+\epsilon^2 w^2|a|^2y^2)v_{yy}
      =\epsilon^2 w^2\big[L_\epsilon v+2y a\cdot\nabla_x v_y
                        -(|a|^2-\operatorname{div}a)y v_y\big].   \tag{3}
\]
Using the uniform tangential estimates on its right gives \(v_{yy}=O_r(\epsilon^2)\) in \(C_x^r L_y^2\) locally. Since \(v\) is even and \(v_y(x,0)=0\), integrating in \(y\) gives \(v_y=O_r(\epsilon^2)\) also in the sup norm, including all these tangential derivatives. Applying (3) again gives the sup norm bound and continuity for \(v_{yy}\). All estimates hold on the closed fiber via the one-dimensional Sobolev representatives; for \(x\) in the base interior the physical edge seam is absent and the Neumann condition at \(y=\pm1\) is the classical local normal condition. This follows also by integration by parts in (2) now that the required derivatives are continuous.

Thus \(U_\epsilon(x)=v(x,0)\) is uniformly bounded in every \(C^r(K)\), and \(v-U_\epsilon=O_{C_x^r C_y^2}(\epsilon^2)\) there by integration. This and the preceding \(L^2\) convergence imply \(U_\epsilon\to u\) in every local \(C^r\) by compactness, with no claimed convergence rate for \(U_\epsilon\) itself.

## 2. Two substitutions give the uniform quartic expansion

Write \(B_\epsilon=L_\epsilon U_\epsilon\). Substituting \(v=U_\epsilon+O_{C_x^r C_y^2}(\epsilon^2)\) into \(v_{yy}=\epsilon^2 w^2(-\sum_iD_i^2-\lambda_\epsilon)v\), and integrating twice from \(y=0\) with zero first derivative, gives \(v=U_\epsilon+\epsilon^2 w^2 B_\epsilon y^2/2+O(\epsilon^4)\). In the next substitution,
\[
           D_i(w^2 B_\epsilon y^2)=w^2 (\partial_iB_\epsilon)y^2,
\]
so the cancellation also persists under \(D_i^2\). The result is
\[
  v(x,y)=U_\epsilon(x)+\frac{\epsilon^2 w^2 B_\epsilon}{2}y^2
                      +\frac{\epsilon^4 w^4 L_\epsilon B_\epsilon}{24}y^4
                      +O_{C_x^r C_y^2}(\epsilon^6)                \tag{4}
\]
for each fixed local \(r\), using two more tangential derivatives in earlier bounds as needed.

At the upper boundary the outward normal is proportional to \((-\epsilon\nabla w,1)\). In rescaled coordinates the exact Neumann condition reads
\[
             v_y(x,1)=\epsilon^2 w\,\nabla w\cdot
                                      (\nabla_x v-a v_y)(x,1).
\]
Insert (4) and divide by \(\epsilon^2 w^2\) to obtain the local differential identity
\[
 B_\epsilon=a\cdot\nabla U_\epsilon+\epsilon^2
     \left[\frac w2\,\nabla w\cdot\nabla B_\epsilon
                    -\frac{w^2}{6}L_\epsilon B_\epsilon\right]+O_{C_x^r}(\epsilon^4).
                                                                        \tag{5}
\]
In particular the \(y^2\) contribution at a tangential stationary point of \(U_\epsilon\) is fourth order rather than second order.

## 3. Profiling by the moving tangential maximum and the sign

Choose a small closed ball about \(x_0\) on which \(D^2u\) is uniformly negative definite and \(u(x_0)\) is strictly above its values on the ball boundary. Local \(C^2\) convergence and (4) make \(U_\epsilon\) and every \(v(\cdot,s)\), \(0\le s\le1\), strictly concave on the ball with interior unique maximizer for small \(\epsilon\). Let \(x_\epsilon\) maximize \(U_\epsilon\), so \(x_\epsilon\to x_0\), and put \(H_\epsilon=D^2 U_\epsilon(x_\epsilon)\), \(\ell_\epsilon=w^2B_\epsilon/2\), \(j_\epsilon=w^4 L_\epsilon B_\epsilon/24\).

By the uniformly invertible tangential Hessian, the maximizing location for \(v(\cdot,s)\) is
\[
     x_\epsilon-\epsilon^2 s^2 H_\epsilon^{-1}\nabla\ell_\epsilon(x_\epsilon)
                      +O_{C^2_s}(\epsilon^4).
\]
This follows from the stationary equation and Taylor expansion in \(x\); differentiation in \(s\) up to order two uses the same uniformly invertible Hessian, so the error is in the indicated norm. Substituting into (4) yields
\[
 M_\epsilon(s)-M_\epsilon(0)
  =\epsilon^2\ell_\epsilon(x_\epsilon)s^2+
     \epsilon^4\left[j_\epsilon(x_\epsilon)
      -\tfrac12\nabla\ell_\epsilon(x_\epsilon)^{\mathsf T}
                    H_\epsilon^{-1}\nabla\ell_\epsilon(x_\epsilon)\right]s^4
       +O_{C^2_s}(\epsilon^6).                                    \tag{6}
\]

In the following limits evaluate at \(x_0\); put \(H=D^2u(x_0)\), \(W=D^2w(x_0)\), \(B=a\cdot\nabla u\), \(L=-\Delta_x-\lambda\). The weighted equation gives \(Lu=B\); at the critical point, \(B=0\), \(\nabla B=Ha\), and
\[
  LB=-2\,Da:H + a^{\mathsf T}Ha
       = 3 a^{\mathsf T}Ha-\frac2w W:H .
\]
Here \(Da=W/w-aa^{\mathsf T}\), and differentiating \(\Delta u=-B-\lambda u\) evaluates \(a\cdot\nabla\Delta u\) at \(x_0\). By (5) at \(x_\epsilon\), the coefficient \(\epsilon^{-2}\ell_\epsilon(x_\epsilon)\) tends to
\[
       \frac{w^4}{4}a^{\mathsf T}Ha-\frac{w^4}{12}LB
                        =\frac{w^3}{6} W:H .
\]
The bracket in (6) tends to
\[
       \frac{w^4}{24}LB-\frac{w^4}{8}a^{\mathsf T}Ha
                        =-\frac{w^3}{12}W:H .
\]
This proves (1), with \(W:H=\operatorname{tr}(WH)\). In particular the tangential re-maximization term is essential: it cancels the last term depending only on the gradient of \(w\).

Finally \(M_\epsilon'(0)=0\) exactly by reflection and the envelope relation \(M_\epsilon'(s)=v_y\) at the tangential maximizer. At \(s=1\) that point has \(\nabla_x v=0\), so the Neumann condition gives \((1+\epsilon^2|\nabla w|^2)v_y=0\) and \(M_\epsilon'(1)=0\) as well. If the remainder in (1) is \(R_\epsilon\), these endpoints give \(R_\epsilon'(0)=R_\epsilon'(1)=0\), hence \(|R_\epsilon'(s)|\le o(\epsilon^4)\min(s,1-s)\). The leading derivative is \(\epsilon^4 w(x_0)^3T\,s(1-s^2)/3\), which has the sign of \(T\) and magnitude at least a fixed positive multiple of \(\epsilon^4\min(s,1-s)\) when \(T\ne0\). This proves strict monotonicity all the way to both endpoints, and the local-maximum conclusions follow. Under concavity, \(W\) is negative semidefinite and \(H\) negative definite, so \(W:H\ge0\), strictly if \(W\ne0\). Convexity of the thin domain for convex \(\Omega\) and concave \(w\) follows directly from \(|z|\le\epsilon w(x)\) and the triangle inequality.

## Scope and comparison

The first weighted Neumann limit on thin domains is classical in related settings; see [Lu–Rowlett, *Eigenvalues of collapsing domains and drift Laplacians*](https://arxiv.org/abs/1003.0191). the calculation here isolates the fourth-order *profiled hot-spot shift* and justifies its sign locally. [De Dios Pont, *Convex sets can have interior hot spots*](https://arxiv.org/abs/2412.06344), obtains actual counterexamples in high dimension by a different elliptic-to-parabolic limit with many fiber dimensions, not a fixed one-dimensional collapsing fiber. The present sign does not contradict those examples and does not settle their dimension threshold. Nearby literature on first Neumann eigenfunction extrema and on thin-domain spectral expansions did not reveal the exact quartic profile or this local transfer obstruction. Priority remains provisional.
