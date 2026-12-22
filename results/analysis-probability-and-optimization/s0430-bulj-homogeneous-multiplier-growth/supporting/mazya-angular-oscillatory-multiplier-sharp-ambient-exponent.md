# The sharp ambient-dimensional exponent in Maz’ya’s angular multiplier problem

Research draft, 18 December 2026. [Maz’ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, IEOT 90:25 (2018), §4.2, Problem 15, p. 11](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=11), asks for an \(L^p(\mathbb R^n)\) bound \(O(|\lambda|^{(n-1)|1/p-1/2|})\) for the multiplier with angular symbol \(e^{i\lambda\phi(\omega)}\) on the unit sphere, for smooth real \(\phi\). This is the standard homogeneous-of-degree-zero extension of the symbol to nonzero frequencies.

**Theorem.** If \(n\ge2\), \(\phi\in C^\infty(S^{n-1};\mathbb R)\) is nonconstant and \(1<p<\infty\), then
\[
 \boxed{\qquad\|e^{i\lambda\phi(\xi/|\xi|)}\|_{M_p(\mathbb R^n)}
            \asymp_{n,p,\phi} |\lambda|^{\,n|1/p-1/2|}
             \quad (|\lambda|\to\infty).\qquad}
\]
Constant phases have multiplier norm \(1\), as do all phases for \(p=2\). Thus the proposed exponent fails for **every** nonconstant phase at every \(p\ne2\), even if the phase is required to be even on the sphere. There is no dimension loss for oscillations in a degree-zero phase: its gradient rescales inversely to radius, and its Euclidean Hessian has full rank somewhere. In dimension one the two half-line symbols are constant, and their combination of the identity and the Hilbert transform has uniformly bounded \(L^p\) norm.

The stationary-phase and Hardy interpolation tools are classical. For close primary background, [Olmos–Vittone](https://arxiv.org/pdf/1104.1412) give an abstract completeness theorem for maximal-rank nullity leaves on complete manifolds; the flat continuation argument below is analogous but handles the puncture explicitly. [Mooney, Remark 1.3](https://www.math.uci.edu/~mooneycr/SignChange_AIHP.pdf#page=2) records the distinct obstruction to a degree-zero Hessian being nonsingular **everywhere**. [Lebedev, multidimensional Beurling–Helson estimates](https://arxiv.org/abs/1201.0403) concern Fourier coefficient norms on the torus and related local nondegeneracy mechanisms, not the homogeneous Euclidean multiplier statement. Targeted primary and repository searches found no direct earlier answer to Problem 15; this is not a priority certification.

## 1. The nondegenerate frequency patch is automatic

Let \(F(\xi)=\phi(\xi/|\xi|)\) on \(U=\mathbb R^n\setminus\{0\}\), and \(H=D^2F\). Homogeneity gives
\[
                 H(\xi)\xi=-\nabla F(\xi),\qquad
                 |\nabla F(\xi)|\le C/|\xi|.
 \tag{1}
\]
Assume for contradiction the maximal Hessian rank \(r\) is strictly less than \(n\). It is positive (otherwise (1) forces \(F\) constant on connected \(U\)). Its locus \(U_r\) is open, and there is a point \(a\in U_r\) with \(g=\nabla F(a)\ne0\): a gradient identically zero in the open locus would make the Hessian zero there.

On \(U_r\) the gradient fibers are smooth local submanifolds by constant rank, with tangent distribution \(\ker H\). They are locally affine. Indeed, for smooth local kernel fields \(X,Y\), differentiating the equality \(H(X,Y)=0\) in an arbitrary direction \(Z\) gives \(D^3F(X,Y,Z)=0\), because all terms involving derivatives of \(X,Y\) are killed by the other kernel field. By symmetry of third derivatives, differentiating \(HY=0\) along \(X\) therefore gives \(H(D_XY)=0\). Thus the fiber has zero second fundamental form (equivalently, a moving tangent frame along any fiber curve has derivatives within its own tangent span), so a small fiber patch is open in its tangent affine plane.

Take \(v\in\ker H(a)\setminus\{0\}\) and the component \(I\ni0\) of the set of times \(t\) with \(a+tv\in U_r\). By local affinity and open-closed continuation along \(I\), this line stays in the same gradient fiber, with \(v\) in its tangent space at each such \(t\). It cannot meet the origin, since that would make \(v\) parallel to \(a\), whereas \(H(a)a=-g\ne0\).

It also cannot exit \(U_r\) at any finite endpoint. To see this, choose a smooth transverse \(r\)-disk \(q(y)\) through \(a=q(0)\), so that \(D(\nabla F\circ q)(0)\) has rank \(r\), and a smooth local kernel section \(v(y)\in\ker H(q(y))\) with \(v(0)=v\). At each fixed \(t\in I\), for \(y\) small the whole segment from \(q(y)\) to \(q(y)+t v(y)\) lies in \(U_r\): the original segment is compact in that open set. By the same local affine continuation its gradient is constant along the segment. Differentiate the resulting identity at \(y=0\):
\[
                 H(a+tv)\bigl(Dq(0)+t Dv(0)\bigr)
                       =D(\nabla F\circ q)(0).
 \tag{2}
\]
At a finite endpoint \(t_*\) the line point is not zero, so (2) passes to the endpoint by continuity. Its right side has rank \(r\), forcing \(a+t_*v\in U_r\), a contradiction. Hence the line extends to infinity within the gradient fiber, with its fixed nonzero gradient \(g\), contradicting (1). This proves full Hessian rank somewhere.

The same geometric argument works for any smooth nonconstant \(F\) homogeneous of degree \(\alpha<1\), since the two properties needed are \(H(\xi)\xi=(\alpha-1)\nabla F(\xi)\) and decay of the gradient at infinity. This is a rank statement at some point, not a claim of nonsingularity on all rays.

## 2. Lower bound

Choose a small bounded frequency ball \(W\Subset U\) about a point where \(D^2F\) is invertible, shrunk so that \(\nabla F\) is one-to-one on \(W\). Choose a nonnegative smooth frequency bump \(\widehat f\) supported there, positive near the center. There is a fixed ball \(Y\) of positive volume such that for every \(y\in\overline Y\) the phase \(F(\xi)+y\cdot\xi\) has a unique critical frequency \(\xi(y)\) in the support, in the interior where \(\widehat f\) is bounded below. As \(y\) varies, the Hessians at these points are uniformly nondegenerate.

Write \(T_\lambda\) for the multiplier and use Fourier convention \(e^{ix\cdot\xi}\) for inversion up to constants. Uniform stationary phase gives \(|T_\lambda f(\lambda y)|\ge c\lambda^{-n/2}\) for \(y\in Y\) and sufficiently large \(\lambda>0\): the unique leading coefficient is nonzero and uniformly bounded below in absolute value, while the remainder is \(O(\lambda^{-n/2-1})\). Thus the \(L^p\) norm of \(T_\lambda f\) is at least \(c_p\lambda^{n/p-n/2}\), while \(\|f\|_p\) is fixed. For \(\lambda<0\) use the same argument for \(-F\). This proves the claimed bound for \(1<p<2\); adjoint duality with \(T_\lambda^*=T_{-\lambda}\) proves it for \(p>2\).

## 3. Log-free upper bound

Set \(L=\max(1,|\lambda|)\) and take a smooth annular dyadic partition \(\sum_{j\in\mathbb Z}\chi(2^{-j}\xi)=1\) for \(\xi\ne0\). The annular kernel \(K=\mathcal F^{-1}(\chi e^{i\lambda F})\) gives the complete rescaled kernels \(K_j(x)=2^{jn}K(2^j x)\), by degree-zero homogeneity. Both \(K\) and \(\nabla K\) have uniformly bounded \(L^2\) norms by Plancherel and fixed compact frequency support. Also for every \(N\)
\[
           |K(x)|+|\nabla K(x)|\le C_N |x|^{-N}
                              \quad(|x|\ge C_0 L).
 \tag{3}
\]
Indeed the frequency phase \(x\cdot\xi+\lambda F(\xi)\), divided by \(|x|\), has gradient bounded below there on the annulus after choosing \(C_0\) large, and uniformly bounded higher derivatives. Repeated nonstationary integration by parts applies both to amplitude \(\chi\) and to \(\xi_i\chi\). On the complementary ball use Cauchy–Schwarz. In total
\(\|K\|_1+\|\nabla K\|_1\lesssim L^{n/2}\).

For a Hardy atom \(a\) of radius \(r\) centered at the origin, use \(\|a\|_1\le1\), zero integral, and \(\|a\|_2\lesssim r^{-n/2}\). For \(2^j r<1\), cancellation gives
\(\|K_j*a\|_1\le r2^j\|\nabla K\|_1\), summing to \(O(L^{n/2})\). On the ball \(|x|\le C Lr\) bound the whole multiplier by Cauchy–Schwarz and its \(L^2\) norm \(1\), giving \(O(L^{n/2})\). On its complement, for \(2^j r\ge1\) and \(|y|\le r\), the change of variables from \(x-y\) to \(2^j(x-y)\) puts the kernel outside radius \((C-1)Lr\,2^j\); (3) bounds the contribution by \(O((Lr\,2^j)^{n-N})\). Sum over these high \(j\) with any \(N>n\). These estimates apply first to finite frequency sums, uniformly bounded in \(L^2\) by finite overlap; their \(L^2\) convergence and Fatou give the same atom bound for \(T_\lambda\). By translation and atomic decomposition,
\(\|T_\lambda:H^1\to L^1\|\lesssim L^{n/2}\). Now [Fefferman–Stein, *\(H^p\) spaces of several variables*, §5](https://doi.org/10.1007/BF02392215) interpolation with \(L^2\) gives the exact upper power \(L^{n(1/p-1/2)}\) for \(1<p<2\), and adjoint duality gives it for \(p>2\). No extra logarithm or small exponent loss is needed.