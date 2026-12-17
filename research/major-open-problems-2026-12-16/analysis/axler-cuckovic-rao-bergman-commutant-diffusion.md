# A counterexample to the Axler–Čučković–Rao Bergman commutant question

Research draft, 17 December 2026; independently checked in draft; external review pending.

Axler, Čučković and Rao, [*Commutants of analytic Toeplitz operators on the Bergman space*](https://doi.org/10.1090/S0002-9939-99-05436-2), Proc. Amer. Math. Soc. **128** (2000), 1951–1953, ask in the second of their concluding Open Problems: if a bounded harmonic disk symbol is neither analytic nor conjugate analytic, and its Toeplitz operator commutes with that of a bounded measurable disk symbol, must the second symbol be affine in the first? The answer is **no**, already for the harmonic symbol \(z+\bar z\). In fact its bounded-symbol Toeplitz commutant contains an infinite-dimensional family of bounded continuous symbols, and the continuous class admits an exact description in terms of a diffusion hitting the open diameter.

Prior partial results include Louhichi–Rao–Yousef, [*Two questions on products of Toeplitz operators on the Bergman space*](https://faculty.kfupm.edu.sa/MATH/issam/Publications/2Q.pdf), §4, for symbols whose angular Fourier decomposition terminates in one direction, and Le–Tikaradze, [*Commutants of Toeplitz operators with harmonic symbols*](https://nyjm.albany.edu/j/2017/23-76p.pdf), Theorem 2 and its following remark, likewise imposing angular termination. These are not contradicted. The present classification assumes continuity **in the open disk** and boundedness there, not continuity at the rim. The distributional criterion below is valid for every bounded measurable symbol, but no trace characterization for the full merely measurable class is asserted.

## 1. An exact distributional commutator

Use normalized area measure \(dA=dx\,dy/\pi\) in the unit disk and let \(J=T_{z+\bar z}\) on its analytic Bergman space. Set \(R=x^2+y^2\), \(a=y(1-R)\) and
\[
 \mathcal Q=a\Delta-2R\,\partial_y.
\]
For every \(f\in L^\infty(\mathbb D)\) with zero extension \(f^0\) to the plane, one has
\[
 [J,T_f]=0\quad\Longleftrightarrow\quad \mathcal Q f^0=0
 \quad\text{in }\mathcal D'(\mathbb R^2). \tag{1}
\]
Here products of distributions with the smooth polynomial coefficients are unambiguous. To check (1), note first that \(Jz^j=z^{j+1}+\frac{j}{j+1}z^{j-1}\), omitting the second term at \(j=0\). For the distributional adjoint \(\mathcal Q^*\phi=\Delta(a\phi)+2\partial_y(R\phi)\) one has
\[
 \frac i2\mathcal Q^*\phi
  =\partial_z\partial_{\bar z}\bigl[(z-\bar z)(1-z\bar z)\phi\bigr]
     -(\partial_z-\partial_{\bar z})(z\bar z\phi).
\]
In particular, for \(\phi=z^n\bar z^m\),
\[
 \frac{i\mathcal Q^*\phi}{2(n+1)(m+1)}
 =z^n\bar z^{m+1}+\frac{m}{m+1}z^n\bar z^{m-1}
 -z^{n+1}\bar z^m-\frac{n}{n+1}z^{n-1}\bar z^m .
\]
Again omit a term with a negative exponent. Its integral against \(f\,dA\) is exactly \(\langle (J T_f-T_f J)z^n,z^m\rangle\), since \(J\) is self-adjoint. Boundedness makes the monomial tests sufficient for the operator equality. In the other direction a compactly supported distribution annihilating all polynomials is zero: its Fourier transform is entire, with all Taylor coefficients at zero equal to zero. This proves (1).

A bounded commuting symbol is necessarily even in \(y\), a.e. Indeed \(J\) is real symmetric in the orthonormal monomial basis and the constant vector \(1\) is cyclic, because \(J^n1\) has degree \(n\) and leading coefficient 1. If \(S\) commutes with \(J\), its matrix is symmetric for transpose, by testing its bilinear matrix elements on \(J^n1,J^m1\): one can move the real symmetric \(J\) to the other side and get a value depending only on \(n+m\). The transpose of \(T_f\) has symbol \(f(\bar z)\). The bounded symbol map is injective by the density of polynomials in \(z,\bar z\) on the closed disk and their moment identities. Thus \(f(\bar z)=f(z)\) a.e.

## 2. Bounded solutions with any continuous diameter trace

Let \(\mathbb D_+=\{x^2+y^2<1,\ y>0\}\) and solve the diffusion with generator \(\mathcal L=\Delta-2R/[y(1-R)]\,\partial_y\), initially up to its first exit from \(\mathbb D_+\):
\[
 dX_t=\sqrt2\,dW_t^1,\qquad
 dY_t=\sqrt2\,dW_t^2-\frac{2(X_t^2+Y_t^2)}{Y_t(1-X_t^2-Y_t^2)}\,dt.
 \tag{2}
\]
Here the \(W^i\) are independent standard Brownian motions. Coefficients are smooth locally in the domain, so existence and uniqueness hold up to the maximal lifetime \(\tau\).

Up to this lifetime \(R_t=X_t^2+Y_t^2\) solves
\[
 dR_t=2\sqrt{2R_t}\,dB_t+
        \frac{4(1-2R_t)}{1-R_t}\,dt.
\]
The driver \(B\) is the Brownian stochastic integral against the two coordinate drivers with integrand \((X_t,Y_t)/\sqrt{R_t}\); it can be extended after \(\tau\) using the first driver. The scalar diffusion exists globally in \((0,1)\): a scale derivative is \(1/[R(1-R)]\), so the scale diverges at both endpoints, making both nonattainable by the one-dimensional scale test. Pathwise uniqueness on compact subintervals identifies \(R_t\) with this diffusion up to \(\tau\).

Moreover \(Y_t\le y+\sqrt2 W_t^2\) for \(t<\tau\). Accordingly \(\tau\) is finite a.s. and at most the Brownian first zero on the right side. By continuity of \(X\) and of the global scalar \(R\), the limit of \(Y_t=\sqrt{R_t-X_t^2}>0\) exists as \(t\uparrow\tau\); it must be zero (otherwise the full diffusion stays at an interior point and extends). At exit \(R_\tau\in(0,1)\) so \(X_\tau\in(-1,1)\). The construction defines the strong Markov killed diffusion and its exit position.

For any \(g\in C_b((-1,1))\) set
\[
 f_g(x,y)=\mathbb E_{(x,y)}g(X_\tau),\qquad y>0.
\]
This bounded function is \(\mathcal L\)-harmonic and smooth locally in \(\mathbb D_+\). For instance, by strong Markov it is the exit-harmonic-measure integral of its own bounded values at the boundary of any smooth ball with closure in \(\mathbb D_+\); the standard uniformly elliptic local Dirichlet theory gives the asserted regularity. It extends continuously to every open-diameter point \((x,0)\) with value \(g(x)\). Indeed as the initial height tends to zero the Brownian zero bound makes \(\tau\to0\) in probability, uniformly in the initial horizontal position. The Brownian displacement of \(X\) before \(\tau\) tends to zero in probability, by first restricting to \(\{\tau\le t_0\}\) and then letting \(t_0\downarrow0\). Boundedness and local continuity of \(g\) give the trace claim, also when the initial horizontal coordinate varies to a given point of \((-1,1)\). Define \(f_g(x,-y)=f_g(x,y)\).

## 3. No distributional defect at the diameter or rim

In either open half of \(\mathbb D\) the equation \(\mathcal Q f_g=0\) holds classically. The adjoint in real coordinates is
\[
 \mathcal Q^*\phi
 = a\Delta\phi -4xy\phi_x+(2-4y^2)\phi_y-4y\phi . \tag{3}
\]
Fix a compactly supported test function in the disk. Even test functions contribute zero upon integration of \(f_g\mathcal Q^*\phi\), by parity. For an odd test function multiply by an even cutoff in \(y\) which is zero on \(|y|\le\epsilon\), one on \(|y|\ge2\epsilon\), and has first and second derivatives bounded by \(C/\epsilon,C/\epsilon^2\). The errors in (3) are \(a\phi\chi''+2a\phi_y\chi'+(2-4y^2)\phi\chi'\). Since \(a,\phi=O(y)\), these are bounded on the transition slab, and their integral against the bounded symbol tends to zero with its area. This proves the distributional equation through the diameter inside the disk, including the center.

For the rim set \(\delta=1-R\) and cut off an arbitrary plane test function by \(\chi_\epsilon(\delta)=\chi(\log(\delta/\epsilon^2)/\log(1/\epsilon))\) for \(\delta>0\), extended by zero for \(\delta\le0\), where \(\chi\) is a fixed smooth transition from 0 to 1 on \([0,1]\), constant outside. This gives a compactly supported disk test. If \(b=(-4xy,2-4y^2)\) is the first-order coefficient in (3), direct differentiation gives on the transition annulus
\[
 a\Delta\chi_\epsilon+b\cdot\nabla\chi_\epsilon
  =4y\{R(\delta\chi_\epsilon')'-2\delta\chi_\epsilon'\}.
\]
Here primes are \(\delta\) derivatives. We have \(|\delta\chi_\epsilon'|\le C/\log(1/\epsilon)\), and
\(\int_{\epsilon^2}^\epsilon |(\delta\chi_\epsilon')'|\,d\delta
\le C/\log(1/\epsilon)\) by changing to the logarithmic cutoff coordinate. The planar annular area element is \(\tfrac12\,d\delta\,d\theta\) in absolute value. Thus the displayed error tends to zero in \(L^1\), and the other error \(2a\nabla\chi_\epsilon\cdot\nabla\phi\) does too by the same \(\delta\chi_\epsilon'\) bound. Since \(f_g\) is bounded, the resulting equations tend to \(\int_{\mathbb D} f_g\mathcal Q^*\phi=0\). This is precisely \(\mathcal Q f_g^0=0\), with no continuity or differentiability assumption at the circle. By (1), \(T_{f_g}\) commutes with \(J\).

## 4. Exact continuous-symbol characterization and the original question

If a bounded \(f\in C(\mathbb D)\) commutes, (1) gives the elliptic equation on the upper open half-disk, hence smoothness there by local elliptic regularity, and §1 gives reflection symmetry. Its bounded martingale \(f(X_t,Y_t)\), stopped on interior compact exhaustions and then at \(\tau\), gives \(f(x,y)=\mathbb E g(X_\tau)\) for \(g=f|_{(-1,1)}\): continuity at the exit point in the open diameter and bounded convergence justify the limit. Therefore these are exactly the bounded continuous symbols commuting with \(J\), characterized by their arbitrary bounded continuous traces on the open diameter. The map \(g\mapsto f_g\) is linear, positive, unital and injective by the trace; the resulting Toeplitz operators are also distinct by symbol injectivity.

Finally take \(g(x)=x^2\). The resulting \(f_g\) is bounded, continuous and not affine in \(z+\bar z\), since its diameter trace is \(x^2\) whereas that of \(A(z+\bar z)+B\) is \(2Ax+B\). The first symbol \(z+\bar z\) is harmonic and neither analytic nor conjugate analytic. This answers the exact 2000 disk question in the negative, not just an annulus or unbounded-symbol variant.
