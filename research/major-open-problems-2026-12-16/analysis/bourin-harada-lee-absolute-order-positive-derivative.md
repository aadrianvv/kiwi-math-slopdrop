# A unitary transport theorem for increasing functional calculus

**Theorem.** Let \(A,B\) be self-adjoint elements of a unital \(C^*\)-algebra with \(A\preceq B\). Let \(h\) be a real \(C^4\) function on an open interval containing the closed convex hull \(J\) of the two spectra, and assume \(h'>0\) on \(J\). Then some unitary \(U\in C^*(1,A,B)\) satisfies
\[
 h(A)\preceq U h(B)U^*.
\]
If the algebra is represented faithfully and \(B-A\) has strictly positive quadratic form on every nonzero vector, the same is true of \(Uh(B)U^*-h(A)\). More precisely, the entire segment from \(A\) to \(B\) can be conjugated along a norm-\(C^1\) unitary path so that its image under \(h\) is order nondecreasing. This is a positive repair of [Bourin–Harada–Lee Conjecture 2.11, printed p.30 (2012 online / 2014 volume)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/223D29F61734BD21EA58FE540B333224/S0008439500007438a.pdf/subadditivity-inequalities-for-compact-operators.pdf#page=6), whose continuous-increasing assertion fails in the companion note. An arbitrarily small positive norm error is not being taken here, and no spectral gap for \(B-A\) is assumed.

Write \(C=B-A\), \(A_t=A+tC\) for \(0\le t\le1\), and \(g=\sqrt{h'}\). All \(A_t\) have spectrum in \(J\), since the minimum and maximum of \(J\) bound both operands in order and hence bound their convex combinations. Enlarge \(J\) slightly inside the open interval so that \(h'\) stays positive there. On this neighborhood define
\[
 L(a,b)=h^{[1]}(a,b)=\int_0^1h'(a+s(b-a))\,ds,\qquad
 N(a,b)=g(a)g(b)-L(a,b).
\]
The real kernel \(N\) is \(C^3\), symmetric, and vanishes on the diagonal. Thus \(N(a,b)/(b-a)\) extends as a \(C^2\) function by integrating its second-variable derivative on the segment from \(a\) to \(b\). Its extension is antisymmetric and vanishes on the diagonal. The kernel
\[
 k(a,b)=\frac{N(a,b)}{h(b)-h(a)}
       =\frac{N(a,b)/(b-a)}{L(a,b)}
\tag{1}
\]
is likewise real antisymmetric and \(C^2\), because \(L>0\).

## 1. Elementary spectral multipliers and differentiation

For a \(C^2\) kernel \(F\) on a neighborhood of \(J^2\), multiply by a smooth cutoff equal to one on \(J^2\) and periodize in a larger square. Its double Fourier series \(F(a,b)=\sum_{m,n} f_{mn}e^{im\omega a}e^{in\omega b}\) is absolutely summable: Parseval for its derivatives to order two and Cauchy–Schwarz with \(\sum_{m,n}(1+m^2+n^2)^{-2}<\infty\) give \(\sum|f_{mn}|<\infty\). For any self-adjoint \(T\) with spectrum in \(J\) define the norm-convergent multiplier
\[
 \Phi_{F,T}(C)=\sum_{m,n} f_{mn}e^{im\omega T}C e^{in\omega T}.
\]
It depends norm-continuously on \(T,C\) on bounded sets. Its identities can be checked in a faithful Hilbert-space representation by norm approximation of \(T\) by finite spectral step functions with values in \(J\): in the finite-spectral case it acts on the \(a,b\) block \(E_a C E_b\) by multiplication by \(F(a,b)\). It follows by passage to the limit that the definition does not depend on the extension of \(F\), and that adjoint, left or right multiplication by a continuous function of \(T\), and the corresponding scalar kernel operations commute as in the finite-spectral case. The multiplier itself lies in \(C^*(1,T,C)\) by its norm series, even though intermediate spectral step functions need not.

In particular,
\[
 \frac{d}{dt}h(A_t)=\Phi_{L,A_t}(C)
\tag{2}
\]
in operator norm. To verify (2), extend \(h\) periodically after a smooth cutoff and expand its one-variable Fourier series. The coefficients satisfy \(\sum_m |m\widehat h_m|<\infty\) by the same Cauchy–Schwarz argument in one dimension. The Duhamel formula for the exponential derivative in direction \(C\),
\[
 \frac{d}{dt}e^{i\omega m A_t}
 =i\omega m\int_0^1 e^{i\omega m(1-s)A_t}C e^{i\omega m sA_t}\,ds,
\]
is norm-uniformly summable after multiplying these coefficients. For finite spectral \(T\) each integral has scalar multiplier \((e^{im\omega a}-e^{im\omega b})/(a-b)\), with the derivative at equality. Norm spectral-step approximation at \(T=A_t\), and dominated summation, identify the resulting kernel as \(L\). This is the standard divided-difference differentiation mechanism, with no operator-monotonicity hypothesis on \(h\).

## 2. The unitary transport

Let \(K_t=\Phi_{k,A_t}(C)\). It is norm-continuous and skew-adjoint by the real antisymmetry of \(k\). Moreover the commutator with \(h(A_t)\) has multiplier \((h(b)-h(a))k(a,b)=N(a,b)\). Hence (2) yields exactly
\[
 [K_t,h(A_t)]+\frac d{dt}h(A_t)=g(A_t)C g(A_t).
\tag{3}
\]
Solve in norm \(U'_t=U_tK_t,\ U_0=1\); Picard iteration stays in \(C^*(1,A,B)\), and \(K_t^*=-K_t\) makes \(U_t\) unitary (differentiate \(U_tU_t^*\) and \(U_t^*U_t\), using uniqueness of the linear ODE in the latter). Therefore
\[
 \frac d{dt}\bigl(U_t h(A_t)U_t^*\bigr)
   =U_t\,g(A_t) C g(A_t)\,U_t^*\succeq0.
\]
Integrating gives the theorem. In the strict form, \(g(A_t)\) is invertible, so for each fixed nonzero vector the derivative quadratic form is positive at every \(t\) by the hypothesis on \(C\). Integration preserves that strict positivity. This also explains the role of the derivative hypothesis: the correction kernel uses division by the scalar divided difference, and the negative companion has flat points and vanishing derivative on its limiting spectrum.

**Priority scope.** The proof uses classical differentiated functional calculus, not a new derivative formula. The 2012/2014 primary preceding Conjecture 2.11 already observes the compact case with \(Y\ge_a X\ge_a0\) by basis matching; that does not cover arbitrary spectra or give a coherent path. Searches using the conjecture number/text and smooth monotone functional calculus up to exact unitary orbit did not locate the commutator-transport statement. No claim is made for all continuously differentiable increasing functions or for the distinct full Jensen Conjecture 3.3.