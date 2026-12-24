# Planar symmetric homothetic floating bodies near half density

Research draft. Proposed proof, pending independent review.

## 1. Theorem

For a convex body \(K\subset\mathbb R^2\), let \(K_\delta\) be the intersection of closed halfplanes omitting area at most \(\delta\) of \(K\). We use absolute area for \(\delta\) and call \(\delta/|K|\) the relative density. For \(K=-K\) and \(0<\delta<|K|/2\), the intersection is centrally symmetric about zero with interior, so any positive homothety is \(K_\delta=cK\), \(0<c<1\).

**Theorem.** There is an absolute \(c_*>0\) such that, if \(K=-K\), \(0<\delta<|K|/2\), and \(K_\delta=cK\) with \(c\le c_*\), then \(K\) is an ellipse. Equivalently, for some absolute \(\eta>0\) the same conclusion holds for homothetic copies at any relative density in \([1/2-\eta,1/2)\).

There is no proximity or regularity assumption. The endpoint \(c\downarrow0\) is special in dimension two because the limiting equation alone allows nonelliptic curves (for instance the centered regular hexagon of circumradius \(\sqrt{2/\sqrt3}\) equals its symplectic polar). We use the next-order strip inequality even for sequences of nonsmooth bodies, and then a one-dimensional compactness argument that does not assume any relative rate of approach to the disk and to the endpoint.

For the original question see [Schütt and Werner (1994)](https://doi.org/10.1007/BF01264033). [Alfonseca, Nazarov, Ryabogin, Stancu and Yaskin, Theorems 1.1 and 1.2](https://inmabb.criba.edu.ar/revuma/pdf/v69n1/v69n1a07.pdf#page=2) prove planar local symmetric rigidity for a fixed compact interval of scales in \((0,1)\) and give nonsymmetric counterexamples approaching the very endpoint studied here. See also [Zawalski, §3.3](https://arxiv.org/pdf/2507.11850#page=12) for the first-order polar-intersection-body limit for a fixed symmetric body.

**Consequence.** Combining the theorem with the cited planar Theorem 1.1 and [small-cap rigidity](SMALL-CAPS.md) gives one Hausdorff neighborhood of the disk in which symmetric homothetic examples are ellipses, uniformly at **all** relative densities in \((0,1/2)\). This is a local all-scales conclusion; the theorem itself is global only near half density.

## 2. A polar description with a strip cutoff

Write \([v,z]=v_1z_2-v_2z_1\). For a symmetric set \(D\) put
\(P D=\{z:|[v,z]|\le1\ \text{for all }v\in D\}\).
This is the ordinary polar rotated through a right angle. Write \(B\) for the unit disk and
\[
      B(t)=\sqrt{1-t^2},\qquad I=I(c)=\int_{-c}^c B(t)\,dt .
\]
We distinguish \(B\) and the scalar function \(B(t)\) by their arguments. Normalize every homothetic example by an isotropic dilation, rescaling \(\delta\) with area, so that
\[
                       |K|-2\delta=2I.                           \tag{1}
\]
Define the star set
\[
         A=A_c K=\{v:|\{z\in K: |[v,z]|\le c\}|\ge2I\}.
\]
Then
\[
                K=P A,\qquad A\subset P K.                        \tag{2}
\]
Indeed in each unit direction \(u\) let \(s(u)>0\) be the sharp cap height cutting area \(\delta\). It is continuous by strict monotonicity of cap area through the interior. For \(v\ne0\), with \(u\cdot z=[v,z]/|v|\), membership in \(A\) is exactly \(c/|v|\ge s(u)\) by (1). Therefore \(P A=K_\delta/c\). The set \(A\) has continuous positive radial function, and its boundary consists of equality in the slab test. Every point of \(\partial K\) has an active constraint \([v,z]=1\) for some \(v\in\partial A\), up to sign, by compactness. We do not require \(A\) to be convex. All these identities are equivariant under determinant-one linear maps.

Suppose the theorem fails along a sequence \(c\downarrow0\) of nonellipses. Initially use John position \(B\subset K\subset\sqrt2 B\), before imposing (1). Every sharp height is at least \(c\), since \(K_\delta=cK\); at least one is at most \(\sqrt2 c\), by an active constraint. Thus \(|K|-2\delta\asymp c\), by comparison with the two disk slabs, and the dilation in (1) stays bounded above and below by positive constants. Conversely, a relative density tending to \(1/2\) forces \(c\to0\) by the lower slab bound. This explains the equivalence of the two formulations.

Pass to a subsequence with normalized \(K\) converging to a body \(K_0\) containing a fixed disk about zero. Then
\[
                          K_0=P K_0.                             \tag{3}
\]
In fact \(A_c K\to K_0\) radially uniformly. For unit \(u\) and \(v=t u\), \(t\) in any compact subinterval of \((0,\infty)\), the slab has area
\[
                  (4c/t)(\rho_K(u)+O(c)).
\]
Here \(\rho_K\) is the radial function. The upper endpoint of slices parallel to \(u\) is a uniformly bounded concave function of the offset on a fixed interval about zero, hence uniformly Lipschitz on a smaller one; the lower endpoint is treated by symmetry. Comparing with \(2I=4c(1+O(c^2))\) first brackets the cutoff \(t\) in a fixed compact subinterval and then proves the convergence. Now use (2).

## 3. The two-strip inequality

We record a comparison in area-preserving coordinates. Suppose \(e_1=(1,0)\) is a boundary point of \(K\), and \(y=(l,1)\in\partial A\) is an active point, so \([e_1,y]=1\). For every \(b\in[-c,c]\) let \((a(b),b)\in A\) be a continuous choice near \(e_1\), with \(a(-s)+ls>0\) on \([-c,c]\). Then
\[
                   I\le\int_{-c}^c
                        \frac{B(s)^2}{a(-s)+ls}\,ds.              \tag{4}
\]
Indeed the slab at \(y\) is parametrized by \(z=(s+lZ,Z)\), \(|s|\le c\), with unit Jacobian. Its area is \(2I\). By symmetry the integral of the upper \(Z\)-endpoints is \(I\) (the slices are nonempty for small \(c\) in our applications). Applying (2) with \(v=(a(-s),-s)\) gives
\[
            1\ge[v,z]=(a(-s)+ls) Z+s^2,
\]
as asserted.

To produce candidates \(a(b)\), let \((F(t),t)\in K\) be a continuous graph near \(e_1\), with \(F(0)=1\). For \(|s|,|b|\le c\) solve
\[
       X=F\big((s+bX)/a\big),\qquad
       a I=\int_{-c}^c X\,ds.                                    \tag{5}
\]
Then \((a,b)\in A\). Indeed the slab is parametrized by \((X,(s+bX)/a)\), with area element \(dX\,ds/a\); the points in (5) are in \(K\), so by convexity and symmetry the integrated slice lengths are at least \(2\int X\,ds\) before division by \(a\). If \(F\) is the true upper graph and these points are the upper endpoints in the slab coordinates, the area is exactly \(2I\).

We will use (5) for families of graphs uniformly Lipschitz on a fixed interval about zero. For all sufficiently small \(c\), and \(a\in[3/4,5/4]\), the first equation is a contraction near \(X=1\), for example on \([1/2,3/2]\), with constant \(O(c)\), and its solution depends on \(a\) with Lipschitz constant \(O(c)\). Then the second equation is a contraction of \([3/4,5/4]\) into itself for \(a\) after dividing by \(I\). This proves existence, uniqueness there and continuity in \(b\). For \(F=B(\cdot)\) the solutions are
\[
   a_0=B(b),\quad X_0=B(b)B(s)-bs,\quad
   Y_0=(s+b X_0)/a_0=b B(s)+B(b)s.                               \tag{6}
\]

## 4. Smooth lower tests at moving contacts

Let a positive \(C^2\) radial test touch \(\rho_{K_0}\) from below at an angle \(\theta\). Make the contact strict without changing its two-jet by subtracting a local fourth power. At minima of the difference between \(\rho_K\) and the test in a small fixed closed interval around \(\theta\), shift the test vertically for exact lower contact. The resulting tests \(r\) converge in \(C^2\), with contacts at angles tending to \(\theta\). This step is done before measuring any strips.

At such a contact, \(x=r(\theta')e(\theta')\) with \(e(\alpha)=(\cos\alpha,\sin\alpha)\), use the determinant-one frame with columns \(x,\ x'/r^2\), where \(x'\) is the derivative of the radial test curve. In these coordinates the test is \((F(t),t)\) near \(e_1\), with
\[
  F(t)=1-\tfrac12 k t^2+o(t^2),\qquad
  k=\frac{[x',x'']}{[x,x']^3}
    =\frac{r^2+2(r')^2-rr''}{r^6}.                              \tag{7}
\]
The expansion is uniform by convergence of the tests and uniform nonsingularity of the frames; the displayed quotient is unchanged by determinant-one maps and increasing reparametrization. The tested graph belongs to \(K\). Every support line at \(e_1\) must be tangent to the tested curve, so the active point in (4) is \(e_2=(0,1)\), with \(l=0\).

In (5), \(a=1+O(c^2)\), \(X=1+O(c^2)\) by (7). Thus \((s+bX)/a=s+b+O(c^3)\), and \(I/(2c)=1-c^2/6+O(c^4)\) gives
\[
                a(b)=B(b)+\frac{1-k}{2}(b^2+c^2/3)+o(c^2)        \tag{8}
\]
uniformly for \(|b|\le c\). From (4) with \(l=0\) and
\[
                    \frac{B^2}{B+w}=B-w+\frac{w^2}{B+w}          \tag{9}
\]
we have \(\int_{-c}^c(a-B)\le O(c^5)\). Substitution of (8) shows that the limiting \(k\) is at least 1.

Put \(h=1/\rho_{K_0}\), the support function of the ordinary polar. An upper test \(\psi\) for \(h\) yields a lower radial test \(1/\psi\), so (7) gives \(\psi^3(\psi''+\psi)\ge1\) at contact. Consequently
\[
                        h''+h\ge h^{-3}                          \tag{10}
\]
as distributions on the circle. Indeed locally subtract a \(C^2\) double primitive of \(h^{-3}-h\); the resulting continuous function has nonnegative second derivative at every upper test and hence is convex. A violation of convexity on a chord would give a strictly concave quadratic upper test by adding a small concave bump to the chord and sliding it up to contact.

By the planar support-function area formula,
\[
        \tfrac12\int h\,d(h''+h)=|P K_0|=|K_0|
                    =\tfrac12\int h^{-2}\,d\theta .
\]
The formula is valid for nonsmooth support functions by circular convolution and addition of small constants, using uniform convergence of the functions and weak convergence of the curvature measures. Since \(h>0\), (10) is equality. Thus \(h\) is \(C^2\) and \(h''+h=h^{-3}\). Multiplying by \(h'\) makes \((h')^2+h^2+h^{-2}\) constant, hence \((h^2)''+4h^2\) constant. Therefore \(h^2\) is a positive quadratic form on unit directions, and \(K_0\) is an ellipse. By (3) its area is \(\pi\), so a fixed determinant-one transformation takes it to \(B\).

This proves convergence to the disk after normalization, not yet rigidity of the approximants.

## 5. A nonlinear mean inequality at the residual scale

We now have \(K\to B\), still with (1)–(2). Use a further determinant-one linear map tending to the identity to make \(\int_K xx^{\mathsf T}\,dx\) a scalar matrix, by its inverse square root with a determinant normalization. Write
\[
      \rho=\rho_K,\qquad \epsilon=\|\rho-1\|_\infty>0,\qquad
      f=(\rho-1)/\epsilon.
\]
Thus \(\epsilon\to0\), \(\|f\|_\infty=1\), and the degree-two Fourier coefficients of \(f\) are \(O(\epsilon)\), by expanding the second moments which integrate \(\rho^4 e e^{\mathsf T}\) up to a constant. The mean need not be normalized. We have \(\operatorname{Lip}\rho=O(\sqrt\epsilon)\): use that \(1/\rho\) is a support function between \(1\pm O(\epsilon)\), so supporting points have tangential component \(O(\sqrt\epsilon)\) by Pythagoras, bounding angular derivatives. All estimates below hold for arbitrary relative rates of \(\epsilon,c\downarrow0\).

Fix an angle \(\theta\), put \(R=\rho(\theta)\), rotate its radial direction to \(e_1\), and apply \(\operatorname{diag}(1/R,R)\). The transformed radial function is
\[
 \widetilde\rho(\beta)=
   \frac{\rho(\theta+\psi_R(\beta))}
        {|(R\cos\beta,R^{-1}\sin\beta)|},
       \qquad \psi_R(\beta)=\arctan(R^{-2}\tan\beta)              \tag{11}
\]
near angle zero. The transformed body has \(\widetilde\rho(0)=1\), \(\|\widetilde\rho-1\|_\infty=O(\epsilon)\), and \(\operatorname{Lip}\widetilde\rho=O(\sqrt\epsilon)\) as before. Its active point \(y=(l,1)\in\partial A\) at \(e_1\) satisfies \(|l|=O(\sqrt\epsilon)\) by \(A\subset P K\) in the transformed coordinates and the inner disk bound.

Use the actual upper graph of the transformed body in (5); it is uniformly Lipschitz near \(e_1\) by concavity and disk comparison. Write \(Y=(s+bX)/a\), and \(\Delta=a-B(b)\). With \(\zeta=\min(\epsilon,\sqrt\epsilon\,c)\), we claim uniformly in \(|s|,|b|\le c\) that
\[
 |\Delta|+|X-X_0|\le C\zeta,\qquad
 X-X_0=\frac{\rho(\theta+\psi_R(\arcsin b+\arcsin s))-R}{R}
                                      +O(\epsilon c^2).           \tag{12}
\]
Here and below the constants are independent of \(\theta\). To see this, for the angular direction \(\beta\) of \((X,Y)\) we have \(|\beta|\le Cc\), so \(|\widetilde\rho(\beta)-1|\le C\zeta\). Also
\[
 |Y-Y_0|\le Cc(|X-X_0|+|\Delta|),\qquad
 X=\sqrt{\widetilde\rho(\beta)^2-Y^2}.
\]
The square root gives \(|X-X_0|\le C\zeta+Cc|Y-Y_0|\), and \(I\Delta=\int_{-c}^c(X-X_0)\,ds\); taking suprema and absorbing proves the first bound. Now \(|\beta-(\arcsin b+\arcsin s)|\le Cc\zeta\) by (6) and the coordinate bounds. Replacing \(\widetilde\rho(\beta)\) by its value at this reference angle costs \(O(\sqrt\epsilon c\zeta)=O(\epsilon c^2)\). In the square root the \(Y\)-change costs \(O(c^2\zeta)\), and the derivative in radius is \(1+O(c^2)\). Finally the denominator in (11) is \(R+O(\epsilon c^2)\). This proves (12).

Apply (9) in (4) with \(w=\Delta(-s)+ls\). Since \(w=O(\sqrt\epsilon\,c)\) and the linear tilt integrates to zero,
\[
                      \int_{-c}^c\Delta(b)\,db\le C\epsilon c^3 .
\]
By (5)–(6), (12) and \(I\asymp c\) this gives the one-sided mean inequality
\[
 \int p_R(t)\big(f(\theta+t)-f(\theta)\big)\,dt\le C c^2,
                          \qquad R=1+\epsilon f(\theta),           \tag{13}
\]
where \(p_R\) is the probability density of \(\psi_R(\arcsin b+\arcsin s)\) for independent \(b,s\) uniform on \([-c,c]\).

## 6. Energy and uniform convergence

For small \(c,\epsilon\) and \(R,R'\in[1-\epsilon,1+\epsilon]\), \(p_R\) is even and, with positive absolute constants,
\[
 \frac{\gamma_0}{c}\mathbf1_{|t|\le c/2}
 \le p_R(t)\le\frac{C}{c}\mathbf1_{|t|\le4c},
 \qquad |p_R(t)-p_{R'}(t)|\le\frac{C}{c}|R-R'|\mathbf1_{|t|\le4c}. \tag{14}
\]
Indeed the density before \(\psi_R\) is the convolution square of
\(\cos t\,\mathbf1_{|t|\le\arcsin c}/(2c)\). It has the indicated size, lower bound on \(|t|\le3c/4\), and Lipschitz constant \(O(c^{-2})\) by the \(L^\infty\) and total variation bounds \(O(1/c)\) of each factor. Changing variables by \(\psi_R\), its inverse has derivative \(1+O(\epsilon)\), varying by \(O(|R-R'|)\), while the inverse argument on \(|t|\le4c\) varies by \(O(c|R-R'|)\). This gives (14) including the support edges.

Define
\[
 D_L=\frac1c\int_0^{2\pi}\int_{|t|\le Lc}|f(\theta+t)-f(\theta)|^2\,dt\,d\theta .
\]
We claim \(D_4\le C c^2\). First \(D_4\le8^3D_{1/2}\) by telescoping eight equal increments, Cauchy–Schwarz, translation invariance and the change \(t\mapsto t/8\). Multiply (13) by \(1-f(\theta)\ge0\) and integrate. Write \(f'=f(\theta+t)\) only in the following computation. By swapping endpoints and using evenness of the densities, the left integral is
\[
 \frac12\int\!\!\int p_R(t)(f'-f)^2
 +\frac12\int\!\!\int (1-f')\big(p_R(t)-p_{R'}(t)\big)(f'-f),
                   \quad R'=1+\epsilon f'.
\]
The first term is at least \(\gamma_0 D_{1/2}/2\); the second is bounded in absolute value by \(C\epsilon D_4\) by (14). Absorption proves the claim.

Let \(g_c=\varphi_c*f\) for a nonnegative smooth approximate identity of mass one at scale \(c\), supported in \([-c,c]\), of height \(O(1/c)\) and derivative \(O(1/c^2)\). The energy bound gives \(\|g_c-f\|_2=O(c)\) by Jensen and \(\|g_c'\|_2=O(1)\) by subtracting \(f(\theta)\) inside the derivative integral and using Cauchy–Schwarz. Thus along a subsequence \(g_c\to f_*\) uniformly for a continuous \(f_*\), by the one-dimensional \(1/2\)-Hölder estimate. Also \(f\to f_*\) in \(L^2\).

To upgrade \(f\), examine \(A\) **without** the diagonal change in (11). In coordinates rotated by \(\theta\), take \(b=0\) in (5) for the actual upper graph of \(K\). Then \(a=\rho_A(\theta)\) because these are vertical slices \(Y=s/a\) and (5) is equality in the slab test. As in (12), now using only \(|\rho-1|\le\epsilon\), we have \(|a-1|+|X-B(s)|\le C\epsilon\). The angular displacement from \(\arcsin s\) is at most \(Cc\epsilon\), so
\[
 \frac{\rho_A(\theta)-1}{\epsilon}
      =\frac1I\int_{-c}^c f(\theta+\arcsin s)\,ds
                                    +O(c^2+c\sqrt\epsilon).        \tag{15}
\]
In detail, the \(Y\)-displacement is \(O(c\epsilon)\), costing \(O(c^2\epsilon)\) in the square root, the radial slope costs \(O(\epsilon^{3/2}c)\), and the radial derivative factor is \(1+O(c^2)\). The integral operator in (15) has mass \(2c/I=1+O(c^2)\), support radius \(2c\), and kernel bounded by \(C/c\). Replacing \(f\) by \(g_c\) therefore costs \(O(c^{-1/2}\|f-g_c\|_2)=O(\sqrt c)\) uniformly. Hence the left side of (15) converges **uniformly** to \(f_*\).

Now (2) gives \(1/\rho(\theta)=\max_\alpha\rho_A(\alpha)|\sin(\theta-\alpha)|\). Maximizing angles are uniformly \(o(1)\) from \(\theta+\pi/2\) modulo \(\pi\), as \(\rho_A\to1\). Testing at that angle and bounding \(|\sin|\) by 1 at a maximizer, the uniform expansion just obtained gives
\[
        f\ \longrightarrow\ -f_*(\,\cdot+\pi/2\,)
                         \quad\text{uniformly}.
\]
All radial functions are \(\pi\)-periodic. By the \(L^2\) limit we have uniform convergence to \(f_*\) itself, with \(f_*(\theta+\pi/2)=-f_*(\theta)\), \(\|f_*\|_\infty=1\), and zero degree-two coefficients.

## 7. The residual strip inequality

Take any \(C^2\) lower test \(\phi\) for \(f_*\) at \(\theta_0\), making it strict without changing its two-jet. As in §4 we obtain exact lower tests \(\phi_i=\phi+o(1)\) by constant shifts for \(f\), at angles \(\theta_i\to\theta_0\). The corresponding radial tests \(1+\epsilon\phi_i\) are \(C^2\)-close to 1, with contacts as in §4. Use their determinant-one tangent frames, in which \(l=0\). The test graphs satisfy, for \(|t|\le C c\) with any fixed \(C\),
\[
 F(t)=B(t)+\tfrac12\epsilon L\,t^2+o(\epsilon c^2),\qquad
                 L=\phi''(\theta_0)+4\phi(\theta_0).              \tag{16}
\]
We justify the residual-scale remainder. At the origin of the graph the value and first derivative agree with those of \(B(t)\). By (7), \(F''(0)+1=1-k=\epsilon L+o(\epsilon)\). Moreover the family \((F''-B'')/\epsilon\) is equicontinuous in a fixed graph neighborhood, in the sense needed along the sequence. To see this explicitly, parametrize the test curves by angular displacement \(\tau\) from contact. In the adapted frame their coordinate functions \(U_i(\tau),W_i(\tau)\) have the form
\[
      (U_i,W_i)=(\cos\tau,\sin\tau)+\epsilon (P_i,Q_i),
\]
where \(P_i,Q_i\) converge in \(C^2\) locally: in rotated coordinates the frame has columns \((r,0)\), \((r'/r^2,1/r)\) at the contact, and the radial tests are \(1+\epsilon\phi_i\). Here \(W_i'\) is bounded away from zero near zero. The identity
\[
 F''(W_i(\tau))=\frac{U_i''W_i'-U_i'W_i''}{(W_i')^3}
\]
shows, after subtraction of \(B''(W_i(\tau))\) and division by \(\epsilon\), uniform convergence to a continuous function of \(\tau\), by smooth arithmetic on the displayed two-jets and smoothness of \(B\). Composing with the inverse coordinates proves the asserted control. Integrating twice proves (16).

Use these test graphs in (5). Comparing to (6) by the contraction estimates gives \(|X-X_0|+|a-a_0|=O(\epsilon c^2)\). Thus \(Y=(s+bX)/a\) differs from \(Y_0\) by \(O(\epsilon c^3)\), and \(Y_0=s+b+O(c^3)\). By (16) the change in \(B\) due to that \(Y\)-displacement is \(O(\epsilon c^4)\); it follows that
\[
      a(b)=B(b)+\tfrac12\epsilon L(b^2+c^2/3)+o(\epsilon c^2).
\]
Apply (4) with \(l=0\) and (9). The integrated quadratic error is \(O(\epsilon^2 c^5)\), whereas \(\int(a-B)=\tfrac23\epsilon L c^3+o(\epsilon c^3)\). Hence \(L\le0\).

We have proved \(f_*''+4 f_*\le0\) in the lower-test sense, hence as distributions by the concave version of the elementary argument after (10). Translation through \(\pi/2\) changes the sign, so equality holds. Therefore \(f_*\) is a linear combination of \(\cos 2\theta\) and \(\sin 2\theta\), excluded by the degree-two normalization and \(\|f_*\|_\infty=1\). This proves the theorem.
