# Maz’ya Problem 54: uniform boundary layer and uniqueness in the matched class

**Theorem.** Let \(\Omega\subset\mathbb R^2\) be a smooth bounded domain, \(O\in\partial\Omega\), and \(A\) a smooth symmetric positive-definite matrix on \(\overline\Omega\). In the same orthonormal flattened coordinates and with the same frozen angular profile \(U=\kappa\log(1/r)+\phi(\theta)\) as in the [existence companion](mazya-riccati-boundary-logarithmic-family.md), put
\[
 b_0=e_2^TA(O)e_2,\qquad
 F_b(v)=b^{-1}\log(1+e^{bv}),\qquad
 \Phi(\theta)=\phi(\theta)-b_0^{-1}\log\sin\theta.
\]
Here \(\Phi\) extends smoothly to \([0,\pi]\). For each \(C\in\mathbb R\), there is an exact nonnegative classical solution of \(\Delta u+\nabla u^T A\nabla u=0\) with zero continuous boundary value except at \(O\) and
\[
 u_C(r,\theta)= F_{b_0}(U(r,\theta)+C)+O_C(r^\sigma),
 \qquad r\downarrow0,\qquad 0<\theta<\pi, \tag{1}
\]
where the error is **uniform over the entire angular interval**, and \(\sigma>0\) may be chosen independently of \(C\). In particular, writing \(y=r\sin\theta\), the full leading profile is
\[
 b_0^{-1}\log\left(1+e^{b_0(\Phi(\theta)+C)}\,\frac{y}{r^{\,1+\kappa b_0}}\right).
\]
The solution is unique among classical solutions with the same punctured boundary data and the same uniform profile even with just an \(o(1)\) error, and \(u_{C_1}<u_{C_2}\) throughout \(\Omega\) for \(C_1<C_2\). This does not assert uniqueness from a non-tangential profile alone, or that every unbounded solution has (1).

**Scope and prior.** [Maz’ya Problem 54 (2018), §6.8](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=28) is the diagonal case with smooth coefficients strictly positive on the closed domain. The prior [Maz’ya–Slutskiĭ](https://users.mai.liu.se/vlama82/pdf/article2.pdf#page=13) already derives the logarithmic boundary-layer shape and its matching constants in (2.1), (2.8)–(2.14), in particular \(b_0^{-1}\log(1+\eta)\) for solution-independent frozen coefficients. It also gives the exact solution for constant isotropic \(A\) by exponentiation, (0.4)–(0.8). Their general asymptotic solution is a residual estimate for an explicitly constructed function, and §0 just before Definition 1 explicitly excludes exact solvability. The new assertion is uniform value asymptotics of **exact solutions for general smooth variable anisotropy**, and consequently uniqueness in this class, not the formal profile itself. Compare also the [2022/23 Maz’ya chapter](https://doi.org/10.1007/978-3-031-12244-6_35); only its abstract was accessible and no exact matching theorem was located in the targeted comparison. The companion constructed a non-tangential family; (1) is the stronger existence conclusion and no identification with any other construction from non-tangential data alone is needed.

## 1. Strict frozen upper and lower barriers with a bounded angular cusp

In flattened half-disk coordinates \(x=(x_1,y)=r(\cos\theta,\sin\theta)\), the actual operator is
\[
 {\cal R}_x(v)=a:D^2v+\ell\cdot Dv+Q(Dv,Dv),\quad
 a(0)=I,\quad Q(0)=A_0,\quad a-I,Q-A_0=O(r),\quad \ell=O(1).
\]
Matrices and drift are smooth up to the diameter, with \(a,Q\) positive definite. Let \({\cal R}_0(v)=\Delta v+A_0(Dv,Dv)\) denote the frozen operator without drift. In the companion §§1–2, \(U=\kappa s+\phi(\theta)\), \(s=\log(1/r)\), is an exact frozen solution with \(\phi(\pi/2)=0\), and \(\kappa>0\) is given by \((1+\kappa\lambda_1)(1+\kappa\lambda_2)=4\) for the \(A_0\) eigenvalues. Its simple Laurent poles \(\phi'(\theta)=1/(b_0\theta)+O(1)\), \(\phi'(\theta)=-1/[b_0(\pi-\theta)]+O(1)\) have analytic remainders by the transversal analytic phase ODE there, proving the assertion about \(\Phi\).

Use the notation in that companion for the frozen linearization \(L_U=r^{-2}{\cal L}\), where
\[
 {\cal L}=\partial_s^2+\partial_\theta^2+2B_s\partial_s+2B_\theta\partial_\theta.
\]
In particular \(B_s=O(1/d)\), \(B_\theta=1/\theta+O(1)\) on the left and \(-1/(\pi-\theta)+O(1)\) on the right, with \(d=\sin\theta\). The positive weighted mean \(m>0\) of \(B_s\) and the smooth solution \(\chi\) on the closed angular interval from the companion give
\[
 {\cal L}(r^\lambda e^{\lambda\chi})
 =r^\lambda e^{\lambda\chi}\big[-2\lambda m+\lambda^2(1+|\chi'|^2)\big].
\]
For fixed \(0<c<1\), choose \(0<\lambda<\min(1,\kappa b_0(1-c))\) small enough that this last bracket is strictly negative. For \(\eta>0\) sufficiently small put
\[
 \zeta=r^\lambda(e^{\lambda\chi}-\eta d^c).
\]
The angular second derivative and the angular drift on \(-d^c\) have combined leading term \(-c(c+1)d^{c-2}\) at **both** ends. Radial drift on \(r^\lambda d^c\) is \(O(r^\lambda d^{c-1})\). Thus the cusp perturbation has the correct sign on two fixed endpoint strips, and a sufficiently small \(\eta\) keeps the strictly negative sign on the compact middle interval. For some \(b_*>0\) this proves
\[
 \zeta\asymp r^\lambda,\qquad L_U\zeta\le-b_*r^{\lambda-2}d^{c-2},
 \qquad |D\zeta|\lesssim r^{\lambda-1}d^{c-1},\quad
 |D^2\zeta|\lesssim r^{\lambda-2}d^{c-2}. \tag{2}
\]
All inequalities are uniform in \(0<\theta<\pi\); the implicit constants here and below may depend on the smooth coefficients and the fixed \(C\), but not on \(r,\theta\). In particular \(|\partial_1\zeta|\lesssim r^{\lambda-1}\): the \(\partial_\theta/r\) coefficient in \(\partial_1\) is \(-\sin\theta/r\). Likewise \(|\partial_1 U|\lesssim r^{-1}\) and \(|\partial_y U|\lesssim r^{-1}d^{-1}\).

Write \(v_\pm=U+C\pm\zeta\). Its frozen residual is \(\pm L_U\zeta+A_0(D\zeta,D\zeta)\), whose second term is smaller than the magnitude in (2) by \(O(r^\lambda d^c)\). For the frozen composites \(V_\pm^0=F_{b_0}(v_\pm)\), the chain rule gives
\[
 \frac{{\cal R}_0(V_\pm^0)}{F_{b_0}'(v_\pm)}
 ={\cal R}_0(v_\pm)+(1-F_{b_0}'(v_\pm))(b_0I-A_0)(Dv_\pm,Dv_\pm).
\]
The \(22\) entry of \(b_0I-A_0\) is zero, so its quadratic form here is \(O(r^{-2}d^{-1})\) by the separate derivative bounds. The other factor is \(O(\min(1,r^{\kappa b_0}/d))\), since \(e^{b_0v_\pm}=r^{-\kappa b_0}d\,e^{b_0(\Phi+C\pm\zeta)}\). Dividing the absolute perturbation by \(r^{\lambda-2}d^{c-2}\) yields
\[
 O\big(r^{-\lambda}d^{1-c}\min(1,r^{\kappa b_0}/d)\big)
 =O\big(r^{\kappa b_0(1-c)-\lambda}\big)
\]
uniformly, splitting at \(d=r^{\kappa b_0}\). Thus the normalized frozen composites have the strict subsolution sign for \(V_-^0\) and strict supersolution sign for \(V_+^0\), at magnitude at least \((b_*/2)r^{\lambda-2}d^{c-2}\) for small \(r\).

## 2. Match the variable normal ratio; cancel the entire \(y^{-2}\) error

Replacing the frozen by the actual coefficients in \(F_{b_0}(v_\pm)\) would give an uncontrolled normal \(y^{-2}\) residual very close to the flat boundary. Instead let
\[
 b(x)=Q_{22}(x)/a_{22}(x),\qquad B(x)=1/b(x),\qquad
 T_\pm=\kappa\log(1/r)+\Phi(\theta)+C\pm\zeta,
\]
and define
\[
 W=bT_\pm-\log r,\quad
 z=\log y+W,\quad
 Z=\log(1+e^z),\quad
 \sigma_z=\frac{e^z}{1+e^z},\qquad V_\pm=B Z. \tag{3}
\]
A superscript \(0\) on these quantities denotes replacement of \(a,Q,b,\ell\) by \(I,A_0,b_0,0\); \(T_\pm\) is unchanged. In particular \(z^0=b_0v_\pm\), \(\sigma_z^0=F_{b_0}'(v_\pm)\), and these are the frozen composites just analyzed. Direct differentiation yields
\[
 \frac{{\cal R}_x(BZ)}{B\sigma_z}
 =a:D^2z+\ell\cdot Dz+K(Dz,Dz)+
 2(B^{-1}a+ZQ)(DB,Dz)
 +\frac{Z}{B\sigma_z}(a:D^2 B+\ell\cdot DB)
 +\frac{Z^2}{B\sigma_z}Q(DB,DB), \tag{4}
\]
where \(K=(1-\sigma_z)a+\sigma_z BQ\). In particular \(K_{22}=a_{22}\) exactly. Substituting \(z=\log y+W\), the two \(y^{-2}\) terms cancel identically, both in (4) and its frozen counterpart. The first three terms of (4) then reduce to
\[
 a:D^2W+\ell\cdot(DW+e_2/y)+2y^{-1}(Ke_2)\cdot DW+K(DW,DW). \tag{5}
\]

Here are full bounds for the comparison near both lateral rays. Put \(L=1+\log(1/r)\), \(P=1+r^\lambda d^{c-1}\), \(J=1+r^\lambda d^{c-2}\); these three quantities are at least 1 and \(P\le J\). We have \(|T_\pm|\lesssim L,\ |DT_\pm|\lesssim r^{-1}P,\ |D^2T_\pm|\lesssim r^{-2}J\) by (2) and smoothness of \(\Phi\). Thus
\[
 \begin{array}{ll}
 |DW^0|\lesssim r^{-1}P,\quad & |D^2W^0|\lesssim r^{-2}J,\\
 |W-W^0|\lesssim rL,\quad & |D(W-W^0)|\lesssim L+P,\quad
 |D^2(W-W^0)|\lesssim L+r^{-1}J.
 \end{array}
\]
The second line follows by differentiating \(W-W^0=(b-b_0)T_\pm\), using \(|b-b_0|\lesssim r\) and bounded first and second derivatives of \(b\). In particular \(|\sigma_z-\sigma_z^0|\lesssim rL\) by the globally Lipschitz logistic map, hence \(K-K^0=O(rL)\). Since \(y=rd\), the first term of (5) differs from its frozen term by \(O(L+r^{-1}J)\); the drift itself is \(O(r^{-1}(P+d^{-1})+L)\); the third term differs by \(O(r^{-1}Ld^{-1}P)\); the fourth differs by \(O(r^{-1}L^2P^2)\), using the displayed derivative bounds and boundedness of \(K\). Finally, \(Z=O(L)\) as \(z=\log d+bT_\pm\le O(L)\), and \(Z/\sigma_z\le 1+Z\) by \(\log(1+t)\le t\). The remaining three terms of (4) vanish in the frozen situation and are bounded by \(O(r^{-1}L^2(P+d^{-1}))\) using bounded derivatives of \(B\). Combining, the absolute difference between the two normalized residuals is at most
\[
 O\!\left(r^{-1}L^2[J+d^{-1}P+P^2]\right)
 =o\!\left(r^{\lambda-2}d^{c-2}\right).
\]
For the last assertion, multiply the square bracket by \(d^{2-c}\); each summand is uniformly bounded, explicitly \(d^{2-c}+r^\lambda\), \(d^{1-c}+r^\lambda\), and \(d^{2-c}+2r^\lambda d+r^{2\lambda}d^c\). The ratio is consequently \(O(r^{1-\lambda}L^2)=o(1)\).

Since \(B\sigma_z>0\), (3) gives a genuine local subsolution \(V_-\) and supersolution \(V_+\) on a sufficiently small fixed half-disk. Both are nonnegative, and both have zero boundary trace on the diameter off \(O\). Let \(V_0\) mean the formula (3) with \(T_0=\kappa\log(1/r)+\Phi+C\), no cusp perturbation; then \(V_-\le V_0\le V_+\) exactly by monotonicity. All three differ from \(F_{b_0}(U+C)\) by \(O(r^\lambda+rL)=O(r^\lambda)\) uniformly: \(|z-z^0|=O(rL)\), \(\log(1+e^z)\) is 1-Lipschitz and \(O(L)\), \(B-b_0^{-1}=O(r)\), and the shifts \(\pm\zeta\) in the frozen formula cost at most \(|\zeta|\).

## 3. Cap comparison and exhaustion, including the lower barrier

Fix a half-disk of radius \(r_1\) on which the last signs hold and its harmonic cap function \(h\) for \(L_0=a:D^2+\ell\cdot D\), with trace 0 on the diameter and 1 on the open semicircle. As in the companion §3, \(0<h<1\), and \(h\le C_h y\) near \(O\) by the local smooth-boundary estimate for this bounded linear solution with zero flat trace. Also \(h\ge c_h y\) in the entire half-disk: a small positive multiple of \(e^{t y}-1\) is a subsolution for \(t\) sufficiently large (since \(a_{22}t^2+\ell_2t\ge0\)), is \(\le1\) on the cap and vanishes on the diameter. Comparison at the two corner joins uses its vanishing there and \(h\ge0\).

Choose \(k>0\) so \(ka-Q\succeq0\) and \(0<\gamma<k\) so \(\gamma^{-1}Q-a\succeq0\), uniformly on the chart. Then \(H_M=M+k^{-1}\log h\) is a supersolution for every real \(M\). For a positive function \(Y=e^{\gamma v}\), the transformed residual is
\[
 \gamma Y{\cal R}_x(v)={\cal T}(Y):=L_0Y+
 \frac{(\gamma^{-1}Q-a)(DY,DY)}{Y}.
\]
The quadratic perspective is jointly convex and positively homogeneous on positive denominators, equivalently a Cauchy–Schwarz inequality pointwise, so \({\cal T}(Y_1+Y_2)\le{\cal T}(Y_1)+{\cal T}(Y_2)\). Thus the log-sum of two supersolutions at rate \(\gamma\) is a supersolution. Also, wherever \(Y_-=e^{\gamma V_-}-e^{\gamma H_M}>0\), subadditivity applied to \(e^{\gamma V_-}=Y_-+e^{\gamma H_M}\) gives \({\cal T}(Y_-)\ge {\cal T}(e^{\gamma V_-})-{\cal T}(e^{\gamma H_M})\ge0\). Therefore
\[
 w_-=\gamma^{-1}\log\max(1,e^{\gamma V_-}-e^{\gamma H_M})
\]
is a subsolution in the clipping sense: on the positive branch it is smooth and has the subsolution sign, and on the zero branch it compares below every nonnegative solution.

For large fixed \(M\), \(w_-\) is identically zero in an outer annular collar of the half-disk. Indeed, on such a collar \(W\) in (3) is bounded, so \(V_-=O(y)\) uniformly and \(e^{\gamma V_-}-1=O(y)\); on the other hand \(e^{\gamma H_M}\gtrsim e^{\gamma M}y^{\gamma/k}\) with \(\gamma/k<1\). Extend \(w_-\) by zero to the exterior. The same reasoning with \(r\) bounded away from zero on small neighborhoods shows \(w_-=0\) in a relative neighborhood of each point on the true boundary off \(O\). Near \(O\), since \(e^{\gamma V_-},e^{\gamma w_-}\ge1\) and their difference lies in \([0,e^{\gamma H_M}]\), the 1-Lipschitz estimate for \(\log\) on \([1,\infty)\) gives
\[
 0\le V_--w_-\le \gamma^{-1}e^{\gamma H_M}=O(r^{\gamma/k}) \tag{6}
\]
uniformly, using \(h\le C_h y\).

Exhaust \(\Omega\) by smooth truncations excluding shrinking half-disk neighborhoods of \(O\), agreeing with the true domain away from their small joins. Put smooth artificial data \(V_0\), with a smooth cutoff to zero at the joins where \(w_-=0\), and put zero on the true boundary. This gives data between \(w_-\) and \(V_+\) since \(w_-\le V_-\le V_0\le V_+\). The finite smooth Dirichlet solvability and compact-interior estimates in companion §4 apply unchanged: homotopy in the quadratic term, exponential boundary gradient comparison, interior Bernstein and linear estimates. Nonnegative truncation solutions \(u_\epsilon\) compare above \(w_-\).

For the upper comparison take \(r_0<r_1\) fixed, \(q_0=\sup_{r=r_0} h<1\), and let \(M_j\) be the maximum of \(u_\epsilon\) on the half-circle \(r=r_j\). Exterior comparison gives \(M_1\le M_0\), and the supersolution
\[
 S_\epsilon=\gamma^{-1}\log(e^{\gamma V_+}+e^{\gamma H_{M_1}})
\]
is above \(u_\epsilon\) on the cap \(r=r_1\), on the punctured true boundary and on the artificial inner boundary. At the two outer cap joins the target solution is continuously zero and \(S_\epsilon\ge0\). The resulting comparison at \(r=r_0\) implies
\[
 (1-q_0^{\gamma/k})e^{\gamma M_0}
 \le e^{\gamma\sup_{r=r_0}V_+}.
\]
Thus \(M_1\) is bounded independently of truncation, and this fixed bound may be used in \(S_\epsilon\). Near \(O\), \(S_\epsilon-V_+=O(r^{\gamma/k})\) uniformly because \(V_+\ge0\) and \(h\le C_h y\). The uniform boundedness on compact exterior sets and interior local estimates therefore give an exact classical subsequential limit. The companion's boundary exponential comparison on a fixed small neighborhood of each point away from \(O\) gives zero continuous boundary value there. Squeezing between (6) and the fixed upper comparison proves (1) with \(\sigma=\min(\lambda,\gamma/k)\). The exponents can be chosen using just the coefficients and chart; the shrinking radii and constants may depend on \(C\).

Finally, if two classical solutions have the matched profile with the same \(C\) and a uniform \(o(1)\) error, their difference tends uniformly to zero on the shrinking artificial caps. Each difference satisfies a homogeneous linear equation with unchanged elliptic principal part and a first-order coefficient involving the sum of their gradients. Comparing on punctured truncations and taking the cap radius to zero gives equality, applying both signs. For \(C_1<C_2\) the same argument and monotonicity of \(F_{b_0}\) give \(u_{C_1}\le u_{C_2}\); they differ along the angle \(\pi/2\) at small \(r\), and the interior strong maximum principle gives strict inequality. No assertion about arbitrary unbounded solutions is used or obtained.
