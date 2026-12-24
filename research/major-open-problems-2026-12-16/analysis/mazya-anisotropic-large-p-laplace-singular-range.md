# The singular range of the smooth anisotropic additive eigenvalue problem

December 18, 2026. Companion to [The positive additive eigenvalue for a smooth anisotropic critical p-Hamiltonian](mazya-anisotropic-large-p-laplace.md). This note states the changes for \(1<p<2\), including a comparison propagation argument that does not require a general strong comparison principle across critical sets.

**Theorem.** The equation and asymptotic assertions of the companion theorem hold also for \(1<p<2\): on any bounded connected \(C^4\) domain, for any positive \(p\)-homogeneous Hamiltonian \(H\) with its restriction to \(\overline{\Omega}\times S^{n-1}\) strictly positive and \(C^2\), the blow-up problem
\[
 -\Delta_p v+H(x,Dv)+c=0,\qquad v\longrightarrow+\infty
                 \quad (x\to\partial\Omega)
\]
has exactly one \(c>0\), and \(v\) is unique up to a constant. The uniform logarithmic and normal-gradient asymptotics (2) also hold, as does the weak minimax description with the competitors restricted to locally Lipschitz weak subsolutions. No connectedness of the boundary is assumed. Together with the companion this covers the entire exponent range \(1<p<\infty\) of [Maz'ya Problem 48](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=26) under the strengthened smooth uniformly positive boundary hypotheses. Its literal weaker coefficient hypotheses allow the separate counterexample.

## 1. Existence and weak comparison

Use the same regularized finite Dirichlet equation (3). [Gilbarg–Trudinger, Theorem 15.11](https://doi.org/10.1007/978-3-642-61798-0) applies with exponent \(\tau=p-2>-1\) in (15.82): for fixed regularization \(\epsilon>0\), the smallest eigenvalue of \(D_\xi A_\epsilon\) is bounded below by \((p-1)(\epsilon+|\xi|^2)^{(p-2)/2}\), and its largest eigenvalue is at most \((\epsilon+|\xi|^2)^{(p-2)/2}\). These give precisely the lower and upper power conditions at infinity; there is no \(x\)- or value-dependence in the principal term. Also \(\xi\cdot A_\epsilon(\xi)\ge c_p|\xi|^p-C_p\) uniformly for \(0<\epsilon\le1\), sufficient for (10.23) after constant normalization, with \(a_1=b_1=0\). The lower-order signed growth bound is unchanged. Classical regularized comparison at positive discount applies to \(0,B_j\) and to the smooth barriers below.

For the interior supersolution replace the quadratic ball defining function in §1 of the companion by \(R^\ell-r^\ell\), where \(\ell\ge4\) is even and \((\ell-1)(p-1)\ge1\). The function \(A\log[R^\ell/(R^\ell-r^\ell)]\) still has log coefficient \(A\) at the sphere. Near the center its gradient and Hessian have sizes \(O(r^{\ell-1})\) and \(O(r^{\ell-2})\), with the gradient comparable to \(r^{\ell-1}\) for \(r>0\) small; the regularized divergence is uniformly bounded there since its possible singular factor is at most \(|D\Phi|^{p-2}\). At the center its Hessian is zero. For the positive lower bound, use exactly the exterior-centered quadratic \(\psi\) of the companion and take \(\epsilon_j\le b^2\) for large \(j\). Then \(D^2\psi=2bI\), \(|D\psi|\asymp b\), and \(\operatorname{div}A_{\epsilon_j}(D\psi)\gtrsim b^{p-1}\) as before. The collar lower barrier has gradient bounded away from zero and needs no modification.

The explicit regularized Bernstein calculation in §1 of the companion is valid for \(1<p<2\), not just the Leonori–Porretta \(p>2\) reference there: \(B_\epsilon\) remains uniformly elliptic with eigenvalues in \([p-1,1]\), and at \(s=|DU|\) large the estimates \(G\gtrsim s^2,\ |G_x|\lesssim s^2,\ |G_\xi|\lesssim s,\ |g_\xi|\lesssim s^{1-p},\ |(B_\epsilon)_\xi|\lesssim 1/s\) are unchanged. The discount is nonnegative and locally its product with \(U\) is bounded as proved by the modified ball barrier. The subsequent centered compactness uses the \(C^{1,\alpha}\) interior estimate, valid for both singular and degenerate scalar \(p\)-structure, for instance [Tolksdorf (1984), Theorem 1 and conditions (1.3)–(1.7)](https://doi.org/10.1016/0022-0396(84)90105-0). Its range is \(1<p<\infty\); the structural regularization parameter \(\kappa\in[0,1]\) there covers \((\epsilon+|\xi|^2)^{1/2}\asymp\sqrt\epsilon+|\xi|\), the principal term is independent of \(x\) and the unknown, and the lower growth is \(C(1+|\xi|^p)\). In particular it supplies interior \(C^{1,\alpha}\) both for locally bounded weak solutions and uniformly on the locally bounded centered or rescaled families, with bounded structure constants. This completes existence, including the uniform boundary blow-up of the centered limit, verbatim after the stated changes.

For the weak comparisons between limiting locally Lipschitz solutions we give a short argument. On each compact bounded comparison domain, let \(u,v\) be a subsolution and a supersolution with boundary order, either of the same \(F+c=0\) or with the same nonnegative discount. Set \(P=Du,\ Q=Dv,\ R=|P|+|Q|\). The standard secant estimates for \(A(\xi)=|\xi|^{p-2}\xi\) are
\[
 (A(P)-A(Q))\cdot(P-Q)\ge c_p R^{p-2}|P-Q|^2,\quad
 |A(P)-A(Q)|\le C_p R^{p-2}|P-Q|.
 \tag{S1}
\]
The products at \(R=0\) are zero. For completeness they follow by integrating \(D A\) on the segment: its eigenvalues are comparable to \(|\xi|^{p-2}\); the lower bound uses \(|\xi|\le R\) and the negative exponent; the upper bound follows either when \(|P-Q|\le R/4\) and the segment stays away from zero, or by projecting onto the segment direction and integrating \(|t-t_0|^{p-2}\), finite for \(p>1\). On a compact comparison domain, the lower bound controls \(|P-Q|^2\) with a fixed constant. If \(L=\sup(u-v)>0\), test with \(\varphi=(u-v-k)^+\) for \(0<k<L\); it belongs to \(W^{1,2}_0\). The discount contribution has the favorable sign, and the Hamiltonian is locally uniformly Lipschitz in the gradients. Thus
\[
 \|D\varphi\|_2^2\le C\int_{\{k<u-v<L\}} |D\varphi|\varphi
       \le C|\{k<u-v<L\}|^{1/2-1/q}\|D\varphi\|_2^2
\]
for a Sobolev exponent \(q>2\). Here the gradient vanishes almost everywhere on the level set \(u-v=L\). The displayed set has measure tending to zero as \(k\uparrow L\), a contradiction. All comparison domains in §2 of the companion are truncated compact strips or interiors, so this weak comparison replaces the \(p>2\) citation there. The log expansion (4) is at nonzero gradient and still holds, and the constant and weak minimax proofs carry over exactly.

## 2. Half-space lemma in the singular range

The shear/Taylor/lift computation of §3 is unchanged; the matrix \(A(\xi)=I+(p-2)\widehat\xi\otimes\widehat\xi\) is uniformly elliptic with eigenvalues in \([p-1,1]\). We detail the two singular points.

The directional test statements at zero gradient follow again from \(V\) and \(e^{-KV}\) both being weakly \(p\)-subharmonic for \(K\ge\max_{S^{n-1}} H_0/(p-1)\). The chain rule uses bounded weak tests on compact subsets. To justify the elementary normalized test implication in the singular case: if a smooth upper test has negative \(A(e)\)-trace for every unit direction at the contact, this persists on a small ball. Averaging in \(e\) also gives negative ordinary trace there, since \(1+(p-2)/n>0\). The normalized regularized matrix \(I+(p-2)D\varphi\otimes D\varphi/(\epsilon+|D\varphi|^2)\) is a convex combination of \(I\) and the directional matrix. Thus \(\operatorname{div} A_\epsilon(D\varphi)\le0\) throughout the small ball. The flux converges locally uniformly for this fixed smooth test, so \(\varphi\) is weakly \(p\)-superharmonic. Subtracting a small constant after strictifying contact contradicts weak \(p\)-Laplacian comparison, as in the companion. In particular this argument does not divide by the gradient at a critical point.

The angular entries of the lifted trace matrix are still \(p-1\), but now the radial diagonal \(A_{nn}\) may exceed \(p-1\) away from the contact directions. At a penalized axis contact with lifted test \(\Phi\pm\epsilon r^{-\gamma}\), \(r=|Z|\), we have \(\epsilon r^{-\gamma}\le B_0\) as in the companion. In the original gradient coordinates of (5), the tangential components of \(\xi\) are \((r/a)D_X\Phi=o(1)\); the normal component is
\[
 \xi_n=-1+\frac r a(\partial_r\Phi-s\cdot D_X\Phi)
                    \mp\frac{\gamma\epsilon r^{-\gamma}}{a}.
\]
Choose \(\gamma B_0/a<1/4\), so at every sufficiently late contact \(\xi_n\le-1/2\). Thus \(\widehat\xi\to-e_n\) and \(A_{nn}\to p-1\) along these contacts; no directional choice at zero is needed there. The trace of the positive barrier Hessian is consequently at most
\(-c_p\epsilon\gamma r^{-\gamma-2}\) for \(\gamma<1/4\). Decrease \(\gamma\) further to absorb the quadratic gradient errors exactly as in the companion. The upper/lower envelope inequalities and weak Harnack contradiction then apply without change. This proves the uniform boundary-gradient limit by the same frozen-boundary rescaling.

## 3. Propagating a collar contact without a singular weighted Harnack theorem

As in §4 of the companion, scaling \(v\) to \((1-\varepsilon)v\) makes it a strict subsolution of the common-\(c\) equation on one fixed sufficiently small collar, because the boundary gradient has size \(d^{-1}\). The weak comparison of §1 shows \(\sup(v-v')\) is attained on the outer wall of that collar. At a point of attainment the two gradients are both nonzero, and in a small ball their secant directions stay away from zero by the common normal asymptotic. After shifting one solution by a constant, write the nonnegative difference as \(w=v'-v\ge0\) with zero at that point. On the small ball the linearized difference is a uniformly elliptic linear equation with bounded drift, so the standard strong maximum principle makes \(w=0\) on an open patch. No strong theorem across singular common critical points has been used.

We now propagate an open zero patch in this particular large-solution setting. Choose any connected relatively compact Lipschitz subdomain \(D\) containing a smaller open zero patch and the point to which to propagate. Let \(\eta=\chi(v)\) with \(\chi\in C^\infty(\mathbb R;[0,1])\), equal to 1 for values at most a threshold exceeding \(\sup_D v\), and zero above a slightly larger value. Then \(\eta\) is supported compactly inside \(\Omega\) by the uniform boundary blow-up, and on that support \(v,v'\) have bounded gradients. The essential choice is this cutoff in the **solution value**, instead of an arbitrary spatial cutoff.

With \(P=Dv'\), \(Q=Dv\), \(R=|P|+|Q|\), set \(J=A(P)-A(Q)\) and test the difference of the equations with \(\eta^2/(w+\varepsilon)\). By (S1), by \(|H(x,P)-H(x,Q)|\le C R^{p-1}|Dw|\), and by Young's inequality, we get
\[
 \int \eta^2 R^{p-2}|D\log(w+\varepsilon)|^2
 \le C\int \left(R^{p-2}|D\eta|^2+\eta^2 R^p\right)
 \le C_D. \tag{S2}
\]
To see the first bound directly, the flux-cross term is bounded by a constant times \(\int[\eta R^{(p-2)/2}|Dw|/(w+\varepsilon)] R^{(p-2)/2}|D\eta|\), and the lower-order term by the same first factor times \(\eta R^{p/2}\). The last inequality is uniform in \(\varepsilon\) because \(D\eta=\chi'(v)Dv\) and \(R^{p-2}|Dv|^2\le R^p\). At \(R=0\) both flux and gradient differences vanish, and all products involving the weight there mean zero. Thus there is no hypothesis that \(R^{p-2}\) alone is locally integrable, a substantive issue at small \(p\).

On \(D\), \(\eta=1\), and \(R^{p-2}\) is bounded below where \(R>0\) by local boundedness of \(R\) and \(p<2\); where \(R=0\), \(Dw=0\). Hence \(\log[(w+\varepsilon)/\varepsilon]\) has uniformly bounded Dirichlet energy on \(D\) and is zero on the fixed positive-volume open patch. The anchored Poincaré inequality bounds its \(L^2(D)\) norm. As \(\varepsilon\downarrow0\) the log tends to \(+\infty\) wherever \(w>0\), so \(w=0\) on \(D\); continuity makes this pointwise. Such connected subdomains can contain a compact path to any point of \(\Omega\). This gives global uniqueness up to constants for all \(1<p<2\) without assuming any boundary connectivity or regularity of the critical set.

The logarithmic propagation only needs an **already existing open zero patch** and a proper solution-value cutoff. It is not a general strong comparison statement for arbitrary touching solutions of a singular \(p\)-equation on a bounded domain. In particular it does not invoke the dimension- or exponent-dependent comparison-Harnack theorems for more general singular \(p\)-Laplace problems.
