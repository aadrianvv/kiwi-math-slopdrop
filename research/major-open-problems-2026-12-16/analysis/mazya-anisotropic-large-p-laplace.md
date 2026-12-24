# The positive additive eigenvalue for a smooth anisotropic critical \(p\)-Hamiltonian

December 18, 2026. Research draft for hostile review.

**Theorem.** Let \(2\le p<\infty\), let \(\Omega\subset\mathbb R^n\) be a bounded connected \(C^4\) domain, \(n\ge2\), and suppose \(H(x,\xi)\) is positively \(p\)-homogeneous in \(\xi\), with \(H(\cdot,\cdot)|_{\overline\Omega\times S^{n-1}}\) of class \(C^2\) and strictly positive. No convexity or antipodal symmetry is assumed. There is a unique \(c>0\) such that
\[
 -\Delta_p v+H(x,Dv)+c=0,\qquad v(x)\longrightarrow+\infty\quad (x\to\partial\Omega)
 \tag{1}
\]
has a locally bounded \(W^{1,p}_{\rm loc}\) weak solution. This solution is unique modulo additive constants. Writing \(d\) for the distance inside the boundary, \(\pi(x)\) for its nearest boundary point in a collar, \(N=Dd\) for the inward normal there, and
\[
 a(y)=\frac{p-1}{H(y,-N(y))}\quad (y\in\partial\Omega),
\]
every large solution satisfies, uniformly at the boundary,
\[
 v(x)=a(\pi(x))\log(1/d(x))+O(1),\qquad
 d(x)Dv(x)+a(\pi(x))N(x)\longrightarrow0. \tag{2}
\]
In the natural weak subsolution class, \(c=\sup\{b:\ -\Delta_p w+H(x,Dw)+b\le0\ \text{in }\Omega,\ w\to+\infty\text{ at }\partial\Omega\}\).

This is the smoothly up-to-boundary, uniformly positive \(p\ge2\) version of [Maz'ya (2018), Problem 48, §6.2](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=26), with \(v=-u\) and \(H(x,\xi)=Q(x,-\xi)\). The printed hypotheses do not state boundary control on \(Q\); they allow a smooth-interior counterexample, given separately. We make no bounded-domain assertion here for \(1<p<2\). No claim that the pointwise minimax over only \(C^2\) competitors agrees with the weak statement is intended: when \(p>2\), at the interior minimum of a \(C^2\) large function both its \(p\)-Laplacian and its Hamiltonian vanish.

## 1. Preliminaries and existence

Write \(F(v)=-\Delta_p v+H(x,Dv)\) and choose \(0<m\le M<\infty\) with \(m|\xi|^p\le H(x,\xi)\le M|\xi|^p\). Homogeneity and the sphere hypotheses give \(H\in C^1\) also at \(\xi=0\), \(|H_x|\le C|\xi|^p\), \(|H_\xi|\le C|\xi|^{p-1}\), and \(\xi\cdot H_\xi=pH\). We use finite Dirichlet existence for the regularized operator \(A_\epsilon(\xi)=(\epsilon+|\xi|^2)^{(p-2)/2}\xi\) with discount \(\delta>0\), smooth bounded domain and constant boundary data. The precise applicable theorem in the standard second edition of [Gilbarg–Trudinger, §15.5](https://doi.org/10.1007/978-3-642-61798-0) is Theorem 15.11, the divergence-form existence theorem (the local estimate numbered 15.8 is not an existence theorem). Its principal growth exponent in (15.82) is \(p-2>-1\): the smallest eigenvalue of \(D_\xi A_\epsilon\) is \((\epsilon+|\xi|^2)^{(p-2)/2}\), its norm at infinity is \(O(|\xi|^{p-2})\), and \(A_\epsilon\) has no \(x\)- or zero-order dependence. Its lower-order term in the form \(\operatorname{div}A_\epsilon(DU)+B(x,U,DU)=0\) is \(B=-\delta U-H\), of size \(O(|\xi|^p)\) at infinity on bounded zero-order ranges. The size conditions of (10.23) in Theorem 10.9 hold at exponent \(p\) with \(a_1=b_1=0\), since \(\xi\cdot A_\epsilon(\xi)\ge|\xi|^p\) and \(B(x,z,\xi)\operatorname{sgn}z\le M|\xi|^p\). The ordered constants \(0,B_0\) also directly bound the positive-discount Dirichlet homotopy with boundary value \(B_0>0\). This is the type of finite approximation used in [Leonori–Porretta (2016), proofs of Theorems 2.7 and 2.11](https://iris.uniroma1.it/retrieve/e383532a-0e4b-15e8-e053-a505fe0a3de9/Leonori_Large_2016.pdf). The case \(p=2\) is included. One may smooth the Hamiltonian near zero gradients for the differentiated estimate below: retain \(H\) for \(|\xi|\ge1\), use a smooth radial cutoff in a shrinking neighborhood of zero so \(H_\epsilon(0)=0\), \(H_\epsilon\ge0\), and keep the same uniform growth bounds. Only compactly contained balls are used in that estimate.

For weak comparisons on bounded interior subdomains we use Leonori–Porretta, Theorem 4.1(i),(ii),(iii), which recalls the comparison results of [Leonori–Porretta–Riey](https://hdl.handle.net/11573/956225). Part (i) covers positive discount; (iii) covers zero discount with a strict sub- or supersolution, by their condition (4.5), which follows from the displayed derivative growth and Euler identity. For comparisons at fixed \(c>0\), including non-strict ones, part (ii) applies to \(\mathcal H=H+c\) with its sign \(\tau=-1\), because
\[
 -[\xi\cdot\mathcal H_\xi-(p-1)\mathcal H]
       =-H+(p-1)c\ge -M|\xi|^p+(p-1)c .
\]
At \(p=2\) the same comparisons follow from the linear maximum principle for the difference with bounded drift on compact subsets. Local scalar \(C^{1,\alpha}\) estimates for locally bounded weak solutions with natural growth, and for the uniformly structurally controlled \(A_\epsilon\) approximations, are used as in Leonori–Porretta Proposition 4.3, citing [DiBenedetto (1983)](https://doi.org/10.1016/0362-546X(83)90061-5). In particular the estimates on a smaller ball depend on the local \(L^\infty\) bound and growth constants, not higher derivatives of the particular solution or on \(\epsilon\in(0,1]\).

Here are the uniform estimates for the existence passage. Take \(\delta_j\downarrow0\), \(d_j\downarrow0\) within a tubular collar, and \(B_j>0\) with \(\delta_j B_j\to\infty\), and solve the regularized finite Dirichlet problem
\[
 \delta_j U_j-\operatorname{div} A_{\epsilon_j}(DU_j)+H_j(x,DU_j)=0
 \quad (d>d_j),\qquad U_j=B_j\quad (d=d_j),\qquad \epsilon_j\downarrow0 .
 \tag{3}
\]
Here \(H_j=H\) or a smoothing of the kind just described. Constants give \(0\le U_j\le B_j\). For an interior ball \(B_R(z)\Subset\Omega\), use the nonnegative function \(\Phi(x)=A\log[R^2/(R^2-|x-z|^2)]\). For fixed large \(A\), its regularized \(F_\epsilon\) is bounded below by a finite \(-C_R\) uniformly for \(0<\epsilon\le1\). Indeed at the sphere, the leading terms are those of a log of the distance, with coefficient \(mA^p-(p-1)A^{p-1}>0\) times distance to the power \(-p\); the curvature and regularization terms are lower order, and on the remaining compact ball the second derivatives and regularized divergence are bounded (here \(p\ge2\)). Compare with \(\Phi+C_R/\delta_j\) in balls just inside \(B_R(z)\) whose boundary values dominate \(U_j\), possible by the divergence of \(\Phi\). Thus \(\delta_j U_j\) is locally uniformly bounded, for all sufficiently large \(j\) on each compact set. For a positive lower estimate, choose a point \(z_0\notin\overline\Omega\), a large \(R_0>\sup_{\overline\Omega}|x-z_0|\), and \(\psi(x)=b(|x-z_0|^2-R_0^2)\le0\). For \(b>0\) small, \(\operatorname{div} A_{\epsilon}(D\psi)\ge c_1 b^{p-1}\) uniformly, since the Hessian is \(2bI\), \(|D\psi|\) has a positive lower bound of order \(b\), and \(p\ge2\). The \(H_j\) term is \(O(b^p)\) (choose the approximations nonnegative and no larger than \(H\), or take the limit for fixed \(b\)). Hence \(F_{\epsilon_j}(\psi)\le-c_2\) for some \(c_2>0\), and \(\psi+c_2/\delta_j\) is a subsolution of (3) for large \(j\), including the boundary condition. This gives \(\liminf_j\delta_j U_j(x_0)\ge c_2\) at a fixed interior point \(x_0\).

The local gradient bound needed here is [Leonori–Porretta, Theorem 2.5 and Remark 2.6](https://iris.uniroma1.it/retrieve/e383532a-0e4b-15e8-e053-a505fe0a3de9/Leonori_Large_2016.pdf#page=9), with \(\delta_j U_j\) locally bounded, \(h(s)\) in (2.9)–(2.11) comparable to \(s^{p/(p-1)}\) at infinity, and (2.12)–(2.13) from \(|H_\xi||\xi|+|H_x|\le C(H+1)\). For clarity, its natural-homogeneous specialization also follows directly by Bernstein. Put \(a_\epsilon=(\epsilon+|\xi|^2)^{(p-2)/2}\), \(B_\epsilon=I+(p-2)\xi\otimes\xi/(\epsilon+|\xi|^2)\), \(G=H_j/a_\epsilon\) and \(g=a_\epsilon^{-1}\). The equation is \(-B_\epsilon:D^2U+G+\delta U g=0\). For \(s=|DU|\) large, \(G\ge c s^2\), \(|G_x|\le Cs^2\), \(|G_\xi|\le Cs\), \(|g_\xi|\le Cs^{1-p}\), and \(|(B_\epsilon)_\xi|\le C/s\), uniformly in the regularization. Since \(\delta U\) is bounded locally, the equation also gives \(|D^2U|^2\ge c s^4\) for large \(s\). Differentiating and multiplying by the first derivatives gives, for \(z=|DU|^2/2\),
\[
 -B_\epsilon:D^2z+b_\epsilon\cdot Dz+c(|D^2U|^2+s^4)\le C,\qquad
 |b_\epsilon|\le C(s+|D^2U|/s),
\]
in this large-gradient region; the coercive Hessian square absorbs \(G_x\cdot DU=O(s^3)\), and the differentiated discount contributes a nonnegative \(\delta g|DU|^2\) on the left. At an interior maximum of \(\eta z\), with \(\eta=\chi^2\) a compact cutoff and \(|D\eta|\le C\sqrt\eta\), \(|D^2\eta|\le C\), insert \(Dz=-zD\eta/\eta\) and the Hessian product inequality. The right side for \(c(|D^2U|^2+s^4)\) is at most \(C[1+s^2/\eta+s^3/\sqrt\eta+|D^2U|s/\sqrt\eta]\). Young's inequality absorbs half the left side and leaves \(C\eta^{-2}\). This bounds \(\eta z\), including the case where \(s\) is below the threshold. All differentiations are of finite regularized problems, or of further smooth approximants with unchanged bounds.

The connectedness of \(\Omega\) and the local gradient estimate give local uniform bounds on \(v_j=U_j-U_j(x_0)\): join \(x_0\) to finitely many balls covering a given compact set inside a larger compact path neighborhood. The interior \(C^{1,\alpha}\) estimates now give local \(C^1\) subsequential convergence, since \(\delta_j U_j=\delta_j U_j(x_0)+\delta_j v_j\), and one obtains (1) with \(c=\lim\delta_j U_j(x_0)\in(0,\infty)\). To verify the boundary blow-up after centering, fix a sufficiently small outer collar width \(d_0\), and take
\[
 b_\sigma(x)=b_0\log\frac{d_0+\sigma}{d(x)+\sigma}-C_0,\qquad
 0<\sigma<d_0,\quad 0<b_0<(p-1)/M .
\]
The constant \(C_0\ge0\) is chosen from the local bounds so \(b_\sigma\le v_j\) on \(d=d_0\). The leading log computation gives \(F_{\epsilon_j}(b_\sigma)\le-c_3(d+\sigma)^{-p}\) for sufficiently small \(d_0\), uniformly (on this collar the gradient is nonzero and of size \(1/(d+\sigma)\)). This dominates \(\delta_j b_\sigma+\delta_j U_j(x_0)\), bounded above by a log and a fixed constant; the term \(-\delta_j C_0\) helps. Thus \(b_\sigma\) is a subsolution for the centered equation. On the inner wall \(d=d_j\), \(v_j=B_j-U_j(x_0)\to\infty\) since \(\delta_j B_j\to\infty\), so comparison on \(d_j<d<d_0\) is valid for each fixed \(\sigma\) and all sufficiently large \(j\). First let \(j\to\infty\), then \(\sigma\downarrow0\), giving the required uniform blow-up.

## 2. Additive-error logarithmic barriers and uniqueness of the constant

We prove the first assertion in (2) for any locally bounded weak large solution at any fixed real \(c\). Extend the positive \(C^2\) angular coefficient to a small signed tubular neighborhood, maintaining its uniform lower bound. For a normal displacement \(h\) define
\[
 z=d(x)-h,\quad a_h(x)=\frac{p-1}{H(\pi(x)+hN(x),-N(x))},\quad
 G_{h,k}(x)=a_h(x)\log(1/z)+k z^\kappa,\quad k=\pm1,\ 0<\kappa<1 .
\]
Everything is used where \(z>0\) and small. The choice of \(a_h\) on the *shifted* rather than original surface is essential for a bound uniform all the way to \(z=0\). Derivatives of \(a_h\) through order two and of the distance through order two are bounded uniformly, \(Da_h\cdot N=0\), and \(H(x,-N)=(p-1)/a_h+O(z)\). Write \(q=k\kappa z^\kappa/a_h\). The normal derivative of \(G_{h,k}\) is \(-a_h(1-q)/z\), its normal second derivative is \(a_h[1+(\kappa-1)q]/z^2\), the remaining Hessian terms are \(O(z^{-1}+|\log z|)\), and the angular gradient error is \(O(z|\log z|)\). Accordingly
\[
 F(G_{h,k})=(p-1)a_h^{p-1}z^{-p}(1-q)^{p-2}
                     \big[-(\kappa+1)q+q^2\big]
              + O(z^{-p+1}(1+|\log z|)^2).
 \tag{4}
\]
For instance the first bracket before factoring is \((1-q)^p-(1-q)^{p-2}[1+(\kappa-1)q]\), from the Hamiltonian and the normal diffusion, respectively. Since \(\kappa<1\), the leading sign is negative for \(k=1\) and positive for \(k=-1\), with magnitude comparable to \(z^{-p+\kappa}\).

On the collar \(d<d_0\), compare the large solution from above with \(G_{\sigma,-1}\) plus a constant, on \(\sigma<d<d_0\); the barrier diverges at \(d=\sigma>0\) while the solution is finite there. For the lower bound use \(G_{-\sigma,1}\) minus a constant on \(0<d<d_0\); for fixed \(\sigma>0\) the barrier is bounded at \(d=0\) while the solution diverges. Both comparisons take place on truncated compact strips before their inner walls are sent to these limits. The constants at \(d=d_0\) can be chosen uniformly in \(\sigma<d_0/2\), and (4) gives strict comparison with the fixed \(c\) in a sufficiently small collar. Letting \(\sigma\downarrow0\) proves the logarithmic estimate. The upper estimate by itself holds for any locally bounded weak subsolution of \(F(w)+c\le0\), since its upper comparison uses only continuity on compact interior strips, not the boundary blow-up.

If two large solutions have \(c>c'\), then homogeneity gives explicitly
\[
 F((1-\varepsilon)v)+c'
   = c'-(1-\varepsilon)^{p-1}c
         -\varepsilon(1-\varepsilon)^{p-1}H(x,Dv)<0
\]
for small \(\varepsilon>0\), and the logarithmic asymptotic gives \((1-\varepsilon)v-v'\to-\infty\) uniformly at the boundary. Thus \((1-\varepsilon)v\le v'\), even after replacing \(v'\) by \(v'-K\) for arbitrary finite \(K\). This is impossible. The same proof excludes any larger \(c\) realized as a weak subsolution (the upper barrier suffices), proving the variational assertion.

## 3. Frozen anisotropic half-space Liouville theorem

Let \(H_0(\xi)\) be positive \(p\)-homogeneous, \(C^2\) on the sphere, let \(y>0\) denote the last coordinate, and let \(V\) be a locally bounded weak solution of \(-\Delta_p V+H_0(DV)=0\) on the whole half-space. Suppose \(w(x',y)=V(x',y)+a\log y\) is globally bounded, where \(a=(p-1)/H_0(-e_n)\). We prove \(w\) is constant. The anisotropic Hamiltonian cannot in general be eliminated by the Hopf–Cole transformation.

Put \(A(\xi)=I+(p-2)\widehat{\xi}\otimes\widehat{\xi}\), \(g(\xi)=H_0(\xi)/|\xi|^{p-2}\) for \(\xi\ne0\), and \(g(0)=0\). At nonzero-gradient tests the normalized equation is \(-A(DV):D^2V+g(DV)=0\). At a zero-gradient upper test one may choose a unit direction \(e\) with \(A(e):D^2V_{\rm test}\ge0\); similarly at a lower test one may choose a direction giving \(\le0\). Here is why the latter statements are legitimate even for the degenerate equation. Both \(V\) and \(e^{-KV}\), with \(K\ge \max_{S^{n-1}}H_0/(p-1)\), are weakly \(p\)-subharmonic: the latter follows from
\[
 \Delta_p(e^{-KV})=-K^{p-1}e^{-(p-1)KV}
          [H_0(DV)-(p-1)K|DV|^p]\ge0.
\]
A zero-gradient upper test for a weak \(p\)-subharmonic function must have \(A(e):D^2\varphi\ge0\) for some unit \(e\). Otherwise strict negativity holds for every direction by compactness, the test is weakly \(p\)-superharmonic throughout a small ball, and subtracting a small constant after strictifying the contact contradicts weak comparison for the \(p\)-Laplacian. A lower test for \(V\) becomes an upper test for \(e^{-KV}\), with Hessian a negative multiple at zero gradient. At nonzero-gradient contacts one may use the weak equation and local uniform ellipticity (or strict weak comparison with the smooth test). This justifies the directional formulation used below without assuming classical second derivatives everywhere.

Set \(\xi=-e_n+(y/a)Dw\). At the tests just described the normalized equation for \(w\), with the appropriate inequality at upper and lower tests, is
\[
 -A(\xi):D^2w+\frac a{y^2}\big[a g(\xi)-A(\xi)_{nn}\big]=0.
 \tag{5}
\]
At \(\xi=0\) the selected matrix \(A(e)\) is meant in both occurrences. The bracket vanishes at \(-e_n\); its derivative is \((\ell,-2(p-1))\), with \(\ell=aD_{x'}g(-e_n)\) denoting derivative in tangential **gradient coordinates**. Indeed \(g\) is two-homogeneous and the derivative of \(A_{nn}\) vanishes at \(-e_n\). The Taylor remainder is at most \(C|\xi+e_n|^2\) globally: near \(-e_n\) by smoothness, elsewhere by boundedness of \(A\), quadratic growth of \(g\), and \(|\xi+e_n|\) bounded away from zero. This includes any choice at \(\xi=0\). The singular first-order term in (5) is thus \((\ell\cdot D_{x'}w-2(p-1)w_y)/y\), up to \(O(|Dw|^2)\).

Make the tangential shear \(X=x'-s y,\ s=-\ell/[2(p-1)]\), and write \(\widetilde w(X,y)=w(X+s y,y)\). It cancels the tangential singular term. The principal matrix becomes \(J A J^T\) with \(J=\left(\begin{smallmatrix}I&-s\\0&1\end{smallmatrix}\right)\); its normal diagonal stays \(A_{nn}\). Now lift radially by \(W(X,Z)=\widetilde w(X,|Z|)\) for \(Z\in\mathbb R^3\setminus\{0\}\). Assign the diffusion coefficient \(p-1\) to both angular directions in \(Z\), and the matrix \(J A J^T\) to the \((X,Z/|Z|)\) directions. The angular trace accounts for \(2(p-1)\widetilde w_y/y\). More precisely, at a smooth upper test restrict to the radial line through the contact. Along the sphere the test has a minimum, so its angular Hessian trace is at least twice its radial derivative divided by \(|Z|\); at a lower test the inequality reverses. Thus \(W\) satisfies the viscosity inequalities
\[
 \mathcal P^+(D^2W)\ge-C|DW|^2,\qquad
 \mathcal P^-(D^2W)\le C|DW|^2
 \tag{6}
\]
off the axis, with fixed ellipticity constants, and with the more precise trace bounds using the above block matrix in place of Pucci. Here \(\mathcal P^\pm\) are the maximal/minimal traces over matrices with eigenvalues in the corresponding fixed positive compact interval. Most importantly the radial diagonal of the trace matrix is \(A_{nn}\le p-1\), since \(p\ge2\), whereas both angular entries equal \(p-1\).

We extend the upper (respectively lower) inequality to the upper (respectively lower) envelope on the axis. At a strict touching test there, place the upper barrier \(\Phi+\epsilon r^{-\gamma}\), \(r=|Z|\), or the lower barrier \(\Phi-\epsilon r^{-\gamma}\), on a small closed ball. There are interior off-axis contacts approaching the touchpoint along a choice of \(\epsilon\downarrow0\): take a sequence realizing the semicontinuous envelope and choose the penalty negligible on it, use strict separation on the outer sphere, and use its divergence at the axis. At every such contact \(\epsilon r^{-\gamma}\le B_0\) for a fixed \(B_0\) from boundedness of \(W\) and \(\Phi\). In the specified trace matrix the trace of the *positive* penalty Hessian is
\[
 \epsilon\gamma r^{-\gamma-2}
 \{(\gamma+1)A_{nn}-2(p-1)\}
 \le -(1-\gamma)(p-1)\epsilon\gamma r^{-\gamma-2}.
\]
The gradient cross error in (6), relative to the last scale, is \(O(r|D\Phi|)\), and the pure penalty-gradient error is \(O(\gamma\epsilon r^{-\gamma})=O(\gamma B_0)\). Choose \(\gamma>0\) sufficiently small before sending \(\epsilon\) to zero. Both errors are absorbed in the trace margin, with reversed signs for the lower test. This leaves (6) for the unperturbed test in the limit. We do not assume any kind of removability for an arbitrary Pucci operator on a codimension-three axis; it is the special angular-versus-radial trace inequality that makes this step work.

For \(t\) sufficiently large, exponentiation turns \(e^{t W^*}\) and \(e^{-t W_*}\) into subsolutions of \(\mathcal P^+(D^2 f)\ge0\), where \(W^*,W_*\) denote the two envelopes. Indeed the Hessian chain rule adds the positive rank-one term \(t DW\otimes DW\) after a positive factor; its minimal trace absorbs the quadratic error. Let \(M_W,m_W\) be the supremum and infimum off the axis. Then \(e^{tM_W}-e^{tW^*}\) and \(e^{-t m_W}-e^{-tW_*}\) are bounded nonnegative supersolutions of \(\mathcal P^-(D^2f)\le0\) on all of \(\mathbb R^{n+2}\). If \(M_W>m_W\), on at least half the volume of any ball one of these two functions is bounded below by a fixed positive constant by splitting at \((M_W+m_W)/2\) (the axis is null). Along balls of arbitrarily large radius the same function realizes this alternative. The scale-invariant weak Harnack inequality [Caffarelli–Cabré, Fully Nonlinear Elliptic Equations, Theorem 4.8](https://bookstore.ams.org/coll-43) then bounds its infimum on these balls uniformly away from zero, contrary to its global infimum zero off the axis. The inequality for lower-semicontinuous supersolutions follows as usual by inf-convolution on a slightly larger ball: nonnegative bounded inf-convolutions remain supersolutions on the smaller ball, increase to the original function, and one passes their integral estimate by monotone convergence. This proves the Liouville theorem.

## 4. Uniform normal profile and uniqueness of the function

Let any sequence \(x_j\) approach the boundary from within, \(r_j=d(x_j)\), \(y_j=\pi(x_j)\), and let \(R_j\) be rotations sending \(e_n\) to \(N(y_j)\). Pass to a subsequence with \(y_j\to y_0\), \(R_j\to R_0\). The rescaled functions
\[
 V_j(\xi)=v(y_j+r_jR_j\xi)+a(y_j)\log r_j
\]
are uniformly bounded on every compact subset of \(\{\xi_n>0\}\). Indeed in these coordinates \(d=r_j\xi_n+O(r_j^2|\xi|^2)\), the change of the coefficient \(a(\pi)\) is \(O(r_j|\xi|)\), and the bounded logarithmic error in (2) is uniform. The rescaled equation is \(-\Delta_p V_j+H(y_j+r_j R_j\xi,R_j DV_j)+r_j^p c=0\). The same local \(C^{1,\alpha}\) estimates give a subsequential local \(C^1\) limit \(V\) on the whole half-space, solving the frozen equation with \(H_0(\zeta)=H(y_0,R_0\zeta)\). The additive-error bound implies \(|V(\xi)+a(y_0)\log \xi_n|\le C_v\) for every \(\xi_n>0\), with the same constant \(C_v\) on the entire half-space. The just-proved Liouville result gives the normal gradient at \(\xi=e_n\), hence along the original sequence \(r_jDv(x_j)+a(y_j)N(y_j)\to0\). Arbitrary sequences prove the uniform assertion.

Finally, let \(v,v'\) solve (1) for the common \(c>0\). On a fixed sufficiently small collar and for all sufficiently small \(\varepsilon>0\), \((1-\varepsilon)v\) is a **strict** subsolution for the same \(c\), since its residual is
\[
 [1-(1-\varepsilon)^{p-1}]c
       -\varepsilon(1-\varepsilon)^{p-1}H(x,Dv),
\]
and \(H(x,Dv)\gtrsim d^{-p}\). Also \((1-\varepsilon)v-v'\to-\infty\) at the boundary. Comparing on truncated collars and then taking \(\varepsilon\downarrow0\) shows that \(v-v'\) takes its collar supremum on the outer collar wall. On the compact inner domain its supremum is likewise bounded by the maximum on that wall by the comparison in §1 for \(c>0\). The global maximum is therefore attained in the interior. After subtracting that constant, apply the strong comparison principle in [Leonori–Porretta, Theorem 5.1](https://iris.uniroma1.it/retrieve/e383532a-0e4b-15e8-e053-a505fe0a3de9/Leonori_Large_2016.pdf#page=26), recalling Leonori–Porretta–Riey Theorem 1.4; its nonzero value at zero gradient is \(H(x,0)+c=c>0\), and its derivative condition follows from \(|H_\xi|\le C|\xi|^{p-1}\le C|\xi|^{(p-2)/2}\) at \(|\xi|\le1\). For \(p=2\) ordinary strong maximum for the linearized difference suffices. This proves equality up to a constant.

**Priority and scope.** [Leonori–Porretta (2016), DOI 10.1080/03605302.2016.1169286](https://hdl.handle.net/11573/955406), Theorems 2.15–2.17 and Prop. 4.3, prove the isotropic boundary regime with their assumption (2.22). For a \(p\)-homogeneous \(H\) continuous to the boundary that assumption implies \(H(y,\xi)=\beta|\xi|^p\) in *all* directions at each boundary point, with the same \(\beta\). Their critical-growth frozen half-space is thus exactly the case that reduces to a positive \(p\)-harmonic function by exponentiation. Their Remark 2.14 already allows rough two-sided growth for **discounted existence**; the novelty here is not that observation. The variable angular coefficient, the half-space rigidity mechanism, and resulting uniformly normal boundary profile and unique additive eigenpair under nonradial/non-even/nonconvex boundary coefficients are the subject of this result. [Birindelli–Demengel–Leoni (2021), Theorems 1.1, 3.1 and 3.2](https://arxiv.org/pdf/1911.02489) already use the closely related half-space-rigidity-to-boundary-gradient strategy for \(-|Du|^\alpha \mathscr F(D^2u)+|Du|^\beta=f+c_\Omega\), with \(\mathscr F\) depending on the Hessian only and a radial Hamiltonian. Their sliding proof is an important antecedent, not an angular case of the present theorem: the normalized \(p\)-Laplacian here itself depends on the gradient direction, so its differences do not immediately have a uniformly elliptic comparison equation at common zero gradients. The three-dimensional radial lift supplies a different argument. They also require a connected boundary for their nonzero-\(\alpha\) uniqueness result. [Leonori–Porretta (2007/08)](https://doi.org/10.1137/070681363) obtain finer boundary expansions in the Laplacian case with the radial term \(|Du|^q\). No earlier theorem in the present angular scope was found in the targeted searches.
