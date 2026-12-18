# A smooth weighted Laplacian with infinite deficiency indices and no explosion

Research draft, 18 December 2026. [Maz’ya, IEOT 90:25 (2018), §5.9, Problem 30, p. 17](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=17), asks first to show that \(\int_{\mathbb R^n\setminus F}\rho\,dx=\infty\) for every closed finite-harmonic-capacity \(F\) does not ensure essential self-adjointness of the weighted Laplacian, and then for a sharp sufficient condition. The following gives the requested counterexample for every \(n\ge3\), with both deficiency indices infinite and with conservative Friedrichs diffusion. A radial sufficient condition, sharp in the radial class, is recorded at the end; no sharp unrestricted sufficient condition is claimed.

Use smooth strictly positive weights in this note, so the nonnegative symmetric minimal operator \(A=-\rho^{-1}\Delta\) on \(C_c^\infty(\mathbb R^n)\subset L^2(\rho\,dx)\) is densely and unambiguously defined. The Friedrichs extension is denoted by \(A_F\). [Eidus (1990)](https://www.sciencedirect.com/science/article/pii/002203969090081Y) is the cited precursor for the necessary infinite-mass condition; the problem's stronger capacity condition is as printed. Targeted primary-literature and repository searches did not locate this exact smooth construction or the infinite-deficiency strengthening; this is not a certification of priority.

## 1. A Gaussian smoothing of the positive part

Write \(x=(t,z)\) with \(z\in\mathbb R^{n-1}\). Let \(w(z)=a e^{-|z|^2}\), where \(a>0\) is small enough that \(|w\Delta_z w|\le1/2\) everywhere. Let \(\varphi,\Phi\) be the standard normal density and distribution function, and set
\[
 F(s)=s\Phi(s)+\varphi(s)=\mathbb E[(s-N)_+]\quad(N\text{ standard normal}),
 \qquad u(t,z)=w(z)F(t/w(z)).
\]
Here \(F>0\), \(F'=\Phi\), and \(F''=F-sF'=\varphi\). In what follows \(s=t/w(z)\). Differentiating \(wF(t/w)\) first as a function of its two scalar arguments \(t,w\) gives \(u_{tt}=\varphi(s)/w\), \(u_w=\varphi(s)\), and \(u_{ww}=s^2\varphi(s)/w\). Therefore
\[
 \Delta u=\frac{\varphi(s)}{w}B(s,z),\qquad
 B(s,z)=1+s^2|\nabla w|^2+w\Delta w\ \ge\ \tfrac12.
\]
Define \(\rho=\Delta u/u>0\). It is smooth. If \(t\le0\), then \(F(s)\le\varphi(s)\), hence \(\rho\ge 1/(2w^2)\ge1/(2a^2)\) on the entire negative half-space. Every closed set \(F_0\) of finite harmonic capacity has finite volume by the homogeneous Sobolev inequality applied to each compact \(F_0\cap \overline B_R\) and then monotone convergence in \(R\). Thus the capacity-exception condition in Problem 30 holds.

On the other hand, \(u^2\rho=u\Delta u=F(s)\varphi(s)B(s,z)\); making the change \(dt=w\,ds\) shows this is integrable. Indeed \(F(s)\varphi(s)\) has finite polynomial moments of every order, \(\nabla w\) and \(w\Delta w\) are bounded, and \(w\) is integrable in \(z\). In particular \(u\) is nonzero in \(L^2(\rho\,dx)\) and \(\Delta u=\rho u\) there in the weak adjoint sense. More explicitly, for compactly supported smooth \(f\), integration by parts gives \(\langle Af,u\rangle_{L^2(\rho)}=-\langle f,u\rangle_{L^2(\rho)}\), so \(u\in\ker(A^*+1)\). This already rules out essential self-adjointness of the nonnegative \(A\).

## 2. Both deficiency indices are infinite

For every harmonic polynomial \(P\) in \(z\), set \(v_P(t,z)=u(t,z)P(z)\). The same Gaussian integral proves \(v_P\in L^2(\rho\,dx)\). As \(\nabla_z u=\varphi(s)\nabla w\),
\[
             \Delta v_P=P\Delta u+2\varphi(s)\nabla w\cdot\nabla P.
\]
The first term belongs to \(L^2(\rho^{-1}\,dx)\), since its squared weighted norm is \(\int |P|^2u\Delta u\). For the second use \(\rho^{-1}=u/\Delta u\le2w^2F(s)/\varphi(s)\); its squared weighted norm is bounded by a constant times
\[
       \left(\int_{\mathbb R}F(s)\varphi(s)\,ds\right)
       \int_{\mathbb R^{n-1}}w^3|\nabla w|^2|\nabla P|^2\,dz<\infty .
\]
So \(v_P\in D(A^*)\), with \(A^*v_P=-\rho^{-1}\Delta v_P\), by the same compact-test integration by parts.

For \(P\ne0\) the function \(v_P\) is not in the Friedrichs form domain: its derivative \(\partial_t v_P=P(z)\Phi(t/w(z))\) has infinite squared Lebesgue integral on \(t\ge0\). Every Friedrichs form-domain function has square-integrable distributional gradient, since the form on \(C_c^\infty\) is precisely \(\int|\nabla f|^2dx\) and convergence in \(L^2(\rho\,dx)\) implies local \(L^2(dx)\) convergence. In particular \(v_P\notin D(A_F)\).

For \(\lambda=i,-i\), the linear map
\[
              P\ \longmapsto\
          v_P-(A_F-\lambda)^{-1}(A^*-\lambda)v_P
\]
takes values in \(\ker(A^*-\lambda)\). It is injective because a zero value would force \(v_P\in D(A_F)\). Since \(n-1\ge2\) the harmonic polynomials in \(z\) span an infinite-dimensional space (already the real parts of powers of \(z_1+i z_2\) have all degrees). Both deficiency indices are infinite.

## 3. Conservativeness and the scope of the sharpness question

Let \(W\) be Brownian motion with generator \(\Delta\). Its time-change clock \(C_s=\int_0^s\rho(W_\tau)d\tau\) tends to infinity almost surely from every starting point. The first coordinate spends infinite time in \(t\le-1\), and the weight is bounded below there. One elementary justification is to mark consecutive visits to \(-2\) separated by at least a fixed positive time, each finite by recurrence. At each such visit the conditional probability of staying below \(-1\) for that fixed time is a constant \(p>0\), so infinitely many of the disjoint marked intervals contribute, by the strong Markov property. The time-changed diffusion with clock inverse is thus conservative.

For completeness its semigroup is the Friedrichs one: the classical full-support speed-measure time change [Chen–Fukushima, *Symmetric Markov Processes, Time Change, and Boundary Theory*, Chapter 5](https://doi.org/10.23943/princeton/9780691136059.003.0005) gives the Euclidean gradient form on \(\dot H^1(\mathbb R^n)\cap L^2(\rho\,dx)\), with \(\dot H^1\) the finite-energy space embedded in \(L^{2n/(n-2)}(dx)\) for \(n\ge3\). Smooth radial cutoffs \(\chi_R\) approximate every such function in the form norm: besides the vanishing weighted and gradient tails, \(\|f\nabla\chi_R\|_2\lesssim \|f\|_{L^{2n/(n-2)}(R<|x|<2R)}\to0\) by Hölder. Then mollify on each compact support, where \(\rho\) is bounded above and below. Hence \(C_c^\infty\) is a core for that form. Alternatively, without this identification, the same infinite clock and bounded stopped Feynman–Kac martingale imply that every bounded classical solution of \(\Delta v=\rho v\) is zero, in contrast to the unbounded \(L^2(\rho)\) solution above.

A simple **radially sharp** sufficient condition for general smooth positive weights is
\[
             \int_1^\infty r^{n-1}\min_{|x|=r}\rho(x)\,dr=\infty.
 \tag{*}
\]
Indeed any \(v\in\ker(A^*+1)\) is smooth by local elliptic regularity from \(\Delta v=\rho v\), and \(\Delta |v|^2=2|\nabla v|^2+2\rho|v|^2\ge0\). If nonzero, its spherical mean of \(|v|^2\) is bounded below by a positive constant for all sufficiently large radii. Condition (*) contradicts \(v\in L^2(\rho)\), and absence of the defect at \(-1\) is equivalent to essential self-adjointness for this nonnegative symmetric operator (the range of the closed \(A+1\) is closed and then dense). For a smooth radial weight with finite mass, the regular radial solution \(v(0)=1,v'(0)=0\) of \(\Delta v=\rho v\) is positive and bounded. The radial Volterra formula gives
\(v(r)\le1+(n-2)^{-1}\int_0^r s\rho(s)v(s)\,ds\), and \(\int_0^\infty s\rho(s)\,ds<\infty\), so use Grönwall. This is a nonzero \(L^2(\rho)\) defect. Thus (*) is exact for radial weights, but the sharp criterion for arbitrary angularly inhomogeneous weights is not supplied.