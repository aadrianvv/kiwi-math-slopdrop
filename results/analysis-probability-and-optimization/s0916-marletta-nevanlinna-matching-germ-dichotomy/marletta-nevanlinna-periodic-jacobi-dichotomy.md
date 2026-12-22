# When dense Nevanlinna poles do and do not force nearby zeros

Independent spectral-analysis candidate, 17 December 2026.

[Marletta's 2015 AIM questions](https://nsa.fjfi.cvut.cz/problems/04_AIM_2015/2015-22/2015-22_AIM_Marletta.pdf) ask whether poles of meromorphic Nevanlinna functions \(m_n\), whose number tends to infinity in every subinterval of a fixed real interval \(I\), force (i) the zeros of \(m_n-g\) to tend to infinity in every corresponding complex neighborhood and (ii) an \(O(1)\) discrepancy between the local numbers of zeros and poles. The printed hypothesis on \(g\) is complex analyticity near \(I\), without reality or sign. Both assertions are false under those hypotheses, even for Cauchy transforms of positive finitely supported probability measures in a fixed compact set and even when normalized pole counts converge on every subinterval. Clause (i) is true if \(g\) is real on \(I\), but clause (ii) is still false under that restriction (§§1–2).

**Exact periodic replacement.** For finite principal truncations of any fixed real periodic Jacobi matrix, on each open spectral band there are exactly two exceptional analytic targets: the two local Bloch \(m\)-branches. For either exceptional target, in a neighborhood of each compact subinterval there are no zeros of \(m_n-g\), for any \(n\). For any other analytic target every subinterval has a linearly dense zero cloud in every complex neighborhood. More precisely, for fixed sufficiently thin phase rectangles with endpoints at which \(g\) differs from both branches, the counts of zeros and poles have the same explicit linear leading term and a bounded discrepancy. The endpoints restriction is only for the \(O(1)\) assertion as stated, not for local linear density. We use counts with multiplicity; the lower bounds disproving the two clauses hold also for distinct points.

## 1. A free Jacobi obstruction to both printed conclusions

Let \(J_n\) have zero diagonal and off-diagonal entries one, and take \(m_n(z)=\langle e_1,(J_n-z)^{-1}e_1\rangle\), \(m_0=0\). The spectral measure at \(e_1\) is a positive probability measure with all \(n\) eigenvalues as poles: an eigenvector with first entry zero vanishes by the recurrence. The poles are \(2\cos(k\pi/(n+1))\), \(1\le k\le n\), by the sine eigenvectors. Normalized pole count therefore converges on every interior subinterval to the arcsine mass, which is positive on any nontrivial subinterval of \((-2,2)\).

Schur complementation gives \(m_n=T_z(m_{n-1})\) with \(T_z(w)=-1/(z+w)\). On a complex neighborhood of a compact interval within \((-2,2)\), choose the analytic target
\[
 g(z)=\frac{-z+i\sqrt{4-z^2}}2
\]
with positive square root on the real interval. It is a nonzero fixed point of the Möbius map \(T_z\). Equality \(m_n(z)=g(z)\) would give \(0=g(z)\) by injectivity of \(T_z\) on the Riemann sphere applied \(n\) times, impossible. The poles are nonetheless linearly dense. Thus both parts fail even with convergent normalized pole counts, despite the final observation in the 2015 statement; that observation would need an extra hypothesis or narrower interpretation. The negative statement here uses precisely the printed hypotheses.

If \(g\) is real on \(I\), its analyticity makes it continuous there, and between consecutive real poles of a meromorphic Nevanlinna function (simple with negative residues) \(m_n-g\) changes from \(-\infty\) to \(+\infty\). This proves (i) in that case, regardless of quantitative pole distribution. Realness alone does not give (ii).

## 2. Arbitrarily large excess even for a fixed real-on-band target

Fix \(I=(-1,1)\), \(U=\{|\operatorname{Re}z|<3/4,\ |\operatorname{Im}z|<1/4\}\), and
\[
 g(z)=\int_2^3 \frac{dt}{t-z}.
\]
It is fixed and analytic on a complex neighborhood of \(\overline I\), real on \(I\), and is itself a Nevanlinna function in the upper half-plane. For each positive integer \(n\), select \(n\) distinct nonreal points \(\zeta_1,\ldots,\zeta_n\) in the upper half of \(U\), and put \(n\) equally spaced candidate poles strictly between \(-1\) and \(1\). These can have, for example, positions \(-1+2k/(n+1)\), \(1\le k\le n\).

For real \(t\), let \(v(t)\in\mathbb R^{2n}\) have coordinates \(\operatorname{Re}(t-\zeta_l)^{-1}\), \(\operatorname{Im}(t-\zeta_l)^{-1}\), \(1\le l\le n\). The curve \(v([2,3])\) affinely spans \(\mathbb R^{2n}\): a real affine relation on it would give a rational identity in \(t\) whose distinct poles \(\zeta_l,\overline{\zeta_l}\) force each corresponding complex residue, and hence both real coefficients, to vanish. The average \(v_*=\int_2^3 v(t)\,dt\) is in the interior of its compact convex hull. Otherwise a supporting affine functional nonnegative on the curve and zero at \(v_*\) would vanish on the whole curve by continuity and zero average, contradicting full affine span. If \(v_{\rm in}\) is the uniform average over the \(n\) interior poles, choose \(\epsilon_n>0\) so small that
\[
 v_{\rm out}=\frac{v_*-\epsilon_n v_{\rm in}}{1-\epsilon_n}
\]
is still in this convex hull. By Carathéodory's theorem there is a positive finitely supported probability measure on \([2,3]\) with feature vector \(v_{\rm out}\). Form a probability measure \(\mu_n\) from this exterior measure with weight \(1-\epsilon_n\) and the uniform interior measure with weight \(\epsilon_n\), and set \(m_n(z)=\int(t-z)^{-1}\,d\mu_n(t)\).

This forces all \(n\) prescribed upper-half-plane points and all their conjugates to be zeros of \(m_n-g\), with no poles there. There is additionally a real zero in each gap between consecutive real poles in \(U\), by the real argument in §1. Thus the number of zeros in this fixed \(U\) minus the number of poles there is at least \(2n-1\). At the same time normalized pole counts converge on every subinterval of \(I\) to the uniform length fraction. All supports stay inside \([-1,3]\), all measures are normalized, and each is realizable as the spectral measure at the first coordinate of a finite real Jacobi matrix, by orthogonalizing \(1,t,t^2,\ldots\) in its \(L^2\) space. In contrast, if \(g\) is analytic and takes the *opposite* sign of imaginary part to \(m_n\) off the real axis (for example a real-on-\(I\) anti-Nevanlinna function), off-axis roots are excluded there, and \(m_n-g\) is strictly increasing on each real gap. Then there is exactly one zero per interior bounded gap.

## 3. Periodic Jacobi truncations and the two exceptional targets

Fix a real Jacobi matrix with positive off-diagonal coefficients \(a_k\) and real diagonal coefficients \(b_k\), both \(p\)-periodic. Let \(m_n\) be the Cauchy-transform function at the first coordinate of the leading \(n\)-site truncation. For \(n=pN+j\), \(0\le j<p\), Schur complementation gives
\[
 T_k(w)=-\frac1{z-b_k+a_k^2 w},\quad
 T=T_1\circ\cdots\circ T_p,\quad
 t_j=(T_1\circ\cdots\circ T_j)(0),\qquad m_n=T^N(t_j).
 \tag{1}
\]
The case \(j=0\) has \(t_0=0\). A determinant-one matrix representing \(T_k\) is \(a_k^{-1}\bigl(\begin{smallmatrix}0&-1\\ a_k^2&z-b_k\end{smallmatrix}\bigr)\). Its product for \(T\) is conjugate to the inverse of the one-period forward transfer acting on \((u_k,a_{k-1}u_{k-1})\): each matrix for \(T_k\) is conjugate by \(\operatorname{diag}(1,-1)\) to the inverse of the respective forward-transfer matrix, and the product order reverses. Thus its trace is the Floquet discriminant \(\Delta(z)\). In an open band \(I\) where \(|\Delta(x)|<2\), \(T\) has distinct nonreal conjugate fixed points \(r_+(x), r_-(x)\), defined with positive and negative imaginary parts respectively. Each extends analytically near any compact subinterval. Indeed the bottom-left entry of the real matrix for \(T\) is nonzero at every point of the band (otherwise the eigenvalues would be real), and the quadratic discriminant of the fixed-point equation is \(\Delta^2-4\), which is nonzero. These are the two branches of the periodic Bloch \(m\)-function.

Write \(r=r_+\), \(s=r_-\), \(\kappa=T'_z(r)\) (derivative in its argument). The standard identity for a Möbius map with two fixed points gives
\[
 \frac{m_n-r}{m_n-s}=\kappa(z)^N V_j(z),\qquad
 V_j(z)=\frac{t_j-r}{t_j-s} .                                        \tag{2}
\]
In fact the cross-ratio conjugates \(T\) to multiplication by \(T'_z(r)\). Each \(V_j\) is analytic and nonzero near the real compact intervals considered: \(t_j\) is real meromorphic there and can equal neither nonreal branch on the real line; at its poles the ratio extends with value one. It follows at once that \(m_n\) never equals either \(r\) or \(s\) in a suitably thin fixed neighborhood of a compact subinterval, for all \(N\) and all the finitely many remainders \(j\).

We record also the noncritical phase. If \(\rho\) is a local Floquet multiplier for the forward transfer, it is an eigenvalue and \(\rho^{-1}\) is the other. On the band they are nonreal, unimodular and distinct. The multiplier \(\kappa\) is one of \(\rho^{\pm 2}\), since for a determinant-one Möbius matrix the derivative at a fixed point is the inverse square of its eigenvalue on the lifted fixed point. Moreover \(\rho'(x)\ne0\) on the band: choose a local analytic nonzero Floquet solution for this simple matrix eigenspace. If \(\rho'(x)=0\), its spectral-parameter derivative would satisfy the same quasi-periodic boundary conditions as the solution itself and solve \((J_{\rho(x)}-x)u'=u\) on the period, contradicting self-adjointness of the finite Floquet fiber for unimodular \(\rho(x)\). This argument works also for periods one and two, with the wrap terms understood in the finite fiber. Thus a local logarithm \(\kappa(z)=e^{iw(z)}\) gives a real analytic, strictly monotone, noncritical phase \(w\) on the band. It is one-to-one holomorphically on a sufficiently thin complex neighborhood of any compact subinterval: otherwise convergent pairs of distinct preimages approaching the real compact interval would have equal limiting image, hence equal real endpoints by monotonicity, contradicting local invertibility. We call the inverse image of a rectangle in these coordinates a phase rectangle.

## 4. Exact local count outside the two branches

Suppose \(g\) equals neither \(r\) nor \(s\) identically on the band. Lower-index \(g\) denotes the given analytic function, evaluated in the phase coordinate where convenient. Pick compactly contained endpoints \(a<b\) with \(g(a),g(b)\) different from both branches, let \(\alpha=\min(w(a),w(b))\), \(\beta=\max(w(a),w(b))\), and choose \(\eta>0\) sufficiently small. In the fixed phase rectangle
\[
 \alpha<\operatorname{Re} w<\beta,\qquad |\operatorname{Im}w|<\eta,
 \tag{3}
\]
the number of zeros of \(m_{pN+j}-g\) and the number of poles of \(m_{pN+j}\) each equal
\[
   \frac{N}{2\pi}(\beta-\alpha)+O(1).                                 \tag{4}
\]
Constants may depend on the fixed rectangle, background and target, but are uniform in \(N\) and the finitely many \(j\).

For the zero count, algebra in (2) gives the analytic equation
\[
 A_j(w)e^{iNw}-B(w)=0,\qquad A_j=V_j(g-s),\quad B=g-r .               \tag{5}
\]
A solution of (5) never occurs at \(\kappa^N V_j=1\), since that would require \(r=s\). Thus the equation counts zeros with their true multiplicity (divide by the nonzero \(1-\kappa^N V_j\)). The pole count in (2) is the same argument with \(A_j=V_j\), \(B=1\). The functions \(A_j,B\) in (5) are not identically zero, and shrinking \(\eta\) makes them nonvanishing on both vertical sides (by the endpoint condition) and both horizontal sides (avoid the finite number of zeros in the fixed compact neighborhood). No nonvanishing in the interior is needed.

Here is the elementary argument-principle estimate. On the lower horizontal boundary the exponential dominates and its argument variation from left to right is \(N(\beta-\alpha)+O(1)\), by factoring \(A_j e^{iNw}\) and noting that the remaining factor is within \(1/2\) of \(1\) for large \(N\). On the upper horizontal boundary, factor \(-B\) and obtain \(O(1)\) variation. On a vertical line \(w=x+iy\) at either endpoint, the logarithmic derivative in \(y\) of \(|(A_j/B)(w)e^{iNw}|\) is \(-N+O(1)\), so the modulus passes through one at most once. On the part where the modulus is \(>1\), factor \(A_j e^{iNw}\), leaving \(1-(B/A_j)e^{-iNw}\) in the right half-plane. On the part where the modulus is \(<1\), factor \(-B\), leaving \(1-(A_j/B)e^{iNw}\) again in the right half-plane. Each remaining factor has bounded argument variation, and the exponential has constant argument on the vertical line. This yields \(O(1)\) net vertical variation. If a side contains a zero, there is at most one, it is simple by the strict modulus derivative, and an arbitrarily small shift (also taken \(\ll1/N\)) avoids it. Estimates are uniform under such shifts, so this affects the count only by \(O(1)\). The positive orientation has the lower edge traversed left to right. Dividing by \(2\pi\) gives (4).

Because the set of real points where \(g\) hits either branch has isolated points unless \(g\) is identical to a branch, there are eligible endpoints in every nonempty real subinterval. Inside any complex neighborhood of that interval one can choose a positive-width phase rectangle with these endpoints, which proves the linear local lower bound. If endpoints themselves are exceptional, trimming inward and expanding outward to eligible endpoints proves the same normalized asymptotic in fixed sufficiently thin adapted rectangles by squeezing, without claiming their \(O(1)\) count. The density is equivalently the usual band phase measure \(n|\theta(b)-\theta(a)|/(\pi p)+O(1)\) for eligible endpoints, because \(\theta=\arccos(\Delta/2)\) and \(w=\pm2\theta\) up to an additive multiple of \(2\pi\).

## Priority and scope

Coefficient stripping, the quadratic periodic \(m\)-function, and the relation between the band discriminant and the density of states are classical; see [Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf), chapters 2 and 7, and [Damanik–Killip–Simon, *Perturbations of Orthogonal Polynomials With Periodic Recursion Coefficients*, §2](https://annals.math.princeton.edu/2010/171-3/p11), for the two-sheeted meromorphic continuation and periodic Floquet setting. The pole count in (4) is also covered by the stronger real zero-clock results of [Simon, *Fine structure of the zeros of orthogonal polynomials, III*, Theorems 2.1 and 2.6](https://arxiv.org/abs/math/0412336); his transfer-power decomposition (2.36) is the linear version of the mechanism in (2). The new count in (4) is for (m_n-g), not the poles. The additional claims are the counterexamples to the **literal** printed Marletta hypotheses (including for real-on-\(I\) discrepancy), and the complete two-branch exception and sharp local count for analytic targets in the finite periodic model. Targeted searches for Marletta's questions, Jacobi continued-fraction zero counts for an analytic perturbation, and periodic \(m\)-ratio asymptotics did not locate this exact formulation. No uniform \(O(1)\) constant over arbitrary complex neighborhoods or band edges is asserted.
