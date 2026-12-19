# Sharp harmonic continuation from a finite conical shell
Research manuscript, 19 December 2026. Conic companion to the finite-height cylinder theorem. Gardiner–Render's 2018 Questions 4–6, with a sharp domain for Question 4.

## 1. Statements and exact posed scope

Write \(x=\rho(\sin\theta\,\omega,\cos\theta)\in\mathbb R^N\), where \(N\ge3\), \(\rho>0\), \(0\le\theta\le\pi\), and \(\omega\in S^{N-2}\) off the poles. Put \(t=\log\rho\). Fix \(0<\theta_*<\pi/2\) and a finite interval \(I=(t_-,t_+)\). If \(h\) is harmonic on \(\{t\in I,\ 0\le\theta<\theta_*\}\) and continuously zero at \(\theta=\theta_*\), it extends harmonically to
\[
  \{t\in I,\ 0\le\theta<\pi,\ S_{\theta_*}(\theta)<\min(t-t_-,t_+-t)\},
  \tag{1}
\]
where \(S_{\theta_*}=0\) on \(0\le\theta\le\pi-\theta_*\), and otherwise
\[
                 S_{\theta_*}(\theta)=
   \int_{\pi-\theta_*}^{\theta}\sqrt{\sin^2\theta_*\,\csc^2 s-1}\,ds .
   \tag{2}
\]
At every point of the outward angular frontier inside \(I\) specified by equality in (1), there is admissible \(h\) for which the extension diverges to \(+\infty\) along the approach in \(\theta\) at that fixed \(t,\omega\). In particular (1) is the optimal universal domain within the same radial shell.

In the [2018 paper, §3, Questions 4–6, pp. 7–8 of the author manuscript](https://researchrepository.ucd.ie/server/api/core/bitstreams/4f30a1be-c5e2-485e-832d-7d30ee045c45/content#page=8), Question 4 sets \(\theta_*=\arccos\alpha\) with \(0<\alpha<1\), \(I=(0,\log b)\), and asks for \(A_b\setminus L\) with **\(L=\mathbb R^{N-1}\times(-\infty,0]\)**. This printed positive half-shell target is affirmative by (1). The stronger reading with only the negative **axis** removed is false on every finite radial shell, since (2) tends to infinity at \(\pi\). Question 5 asks for a variable collar extension with continuous \(\psi:[1,b]\to(-1,\alpha)\); §4 supplies it. Question 6 asks about a band between two coaxial cones on all positive radii, with both walls zero. It has an extension to \((\mathbb R^{N-1}\setminus\{0'\})\times\mathbb R\), the complement of the full axis, as in the [original author-PDF transcription](https://www.academia.edu/65495307/Extension_results_for_harmonic_functions_which_vanish_on_cylindrical_surfaces) (the repository's automatic transcription mangles the target dimension).

**Prior.** [Gardiner–Render, *Harmonic extension through conical surfaces* (2022), Theorems 1–3 and 12](https://doi.org/10.1007/s00208-021-02310-7) prove whole-radial-range continuation through one cone and angular reflection in a whole-radial-range band, and give a finite-shell sufficient region (Theorem 12) with additional radial margins, not (1). Their introduction describes the first three theorems as answering particular cases of 2018 Questions 4–5. We use Theorem 2 for the variable-band step. [Their 2024-online/2026 survey, §3](https://www.sciencedirect.com/science/article/pii/S0723086924000896?via%3Dihub) gives those whole-radial-range one-wall results; it does not state (1) or the two-wall result below. No new claim is made for infinite-range one-wall cap extension.

## 2. Separation and the universal upper domain

Let \(\beta=(N-2)/2\), and set \(u=e^{\beta t}h\). In log-radius the harmonic equation is
\[
 (\partial_t^2+\Delta_{S^{N-1}}-\beta^2)u=0.
\]
Within the degree-\(n\) angular sector of \(S^{N-2}\), write an angular function as \((\sin\theta)^{-\beta}y(\theta)Y_n(\omega)\). Its angular Dirichlet eigenvalue, after the addition of \(\beta^2\), is \(\lambda^2\) in
\[
 L_n y=-y''+\kappa_n^2\csc^2\theta\,y=\lambda^2 y,\qquad
 \kappa_n^2=(n+(N-3)/2)^2-\tfrac14 .
 \tag{3}
\]
In a cap impose regularity at 0 and zero at \(\theta_*\); in a band impose zero at both endpoints. These are precisely the separated Dirichlet eigenbases, with the displayed conjugation an isometry of the radial \(L^2\) spaces. In the degrees \(n\ge1\) the regular cap endpoint is the Friedrichs endpoint: smooth angular eigenfunctions in degree \(n\) have latitude factor \(O(\theta^n)\) at zero, and the transformed potential is positive and of inverse-square type. Its form domain is \(H_0^1\) by the interval Hardy inequality. The fixed degree \(n=0\) can instead be treated in the original weighted sector near the pole.

The Dirichlet coefficient of any such \(u\) is \(A e^{\lambda t}+B e^{-\lambda t}\), by the equation and smooth Dirichlet regularity at the angular walls on compact time strips. Values at two slices \(t_1<t_2\) give the bound at any \(t_1<t<t_2\) of
\[
 C e^{-\lambda\min(t-t_1,t_2-t)}
 \tag{4}
\]
for that coefficient, where \(C\) is independent of the mode by the slice \(L^2\) bounds and a positive first eigenvalue. The number of modes up to \(\lambda\le R\) is polynomial in \(R\): Dirichlet min–max with zero extension to the sphere bounds it by the full-sphere counting function. Normalized angular eigenfunctions have polynomial supremum on the original smooth cap or band by elliptic estimates, and the transformed radial derivatives at \(\theta_*\) have polynomial bounds as well. For the latter, on a fixed closed interval in the original chart adjoining the wall the weights are bounded away from zero, angular Dirichlet energy controls the first derivative in \(L^2\), and (3) and the one-dimensional \(H^1\) supremum bound control \(y'\).

In the cap and in any band with upper endpoint \(\theta_*\), for \(n\ge1\) Rayleigh gives \(q=\lambda/\kappa_n\ge q_0=\csc\theta_*\), since \(\csc^2 s\ge q_0^2\) on the original interval. Use the elementary transfer estimate of the companion cylinder argument: for \(y''=\kappa^2 V y\) set \(X=(\sqrt{|V|+\epsilon^2}\,y,y'/\kappa)\). The absolute logarithmic norm derivative is at most \(\kappa(\sqrt{V_+}+\epsilon)+|(\log\sqrt{|V|+\epsilon^2})'|\). With \(V=\csc^2\theta-q^2\), the latter term is uniformly bounded on any closed interior angular interval for fixed \(\epsilon\), even at a turning point in the a.e. sense. Thus transfer to \(\theta\ge\theta_*\), on such compacts, costs polynomial factors times
\[
  e^{\lambda(\int_{\theta_*}^{\theta}\sqrt{(q^{-2}\csc^2 s-1)_+}\,ds+\epsilon')}.
 \tag{5}
\]
Here \(\epsilon'>0\) can be arbitrarily small, and \(q_0>0\) allows the error to be measured in units of \(\lambda\). The integral decreases in \(q\), and at \(q_0\) is exactly (2), including its zero portion. For \(n=0\) on compact angular intervals, \((y,y'/\lambda)\) has a system with skew leading part and \(O(1/\lambda)\) symmetric part at large \(\lambda\), so transfer is polynomially bounded. The finite low modes cause no restriction.

Choose \(t_1,t_2\) near the ends of \(I\) on any compact set satisfying (1). Combining (4) and (5) with a positive exponential margin gives a locally uniformly convergent expansion into harmonic modes after multiplying back by \(e^{-\beta t}\). The transverse \(L^2\) identity shows equality on the original cap away from the pole, so it glues with the original function, including the positive axis. This proves (1).

## 3. Sharpness: escaping the full-sphere spectrum

Let \(\lambda_n\) be the lowest degree-\(n\) cap frequency, and \(y_n\) its eigenfunction normalized by \(\int_0^{\theta_*}y_n^2=1\). Rayleigh lower and fixed test functions supported arbitrarily near the outer wall give \(\lambda_n/\kappa_n\to q_0\). Also
\[
  (\kappa_{n+1}^2-\kappa_n^2)q_0^2
  \le \lambda_{n+1}^2-\lambda_n^2
  \le(\kappa_{n+1}^2-\kappa_n^2)(\lambda_n/\kappa_n)^2 .
\]
This follows by applying the two Rayleigh infima to the corresponding potential difference, and using \(\int \csc^2 s\,y_n^2\le(\lambda_n/\kappa_n)^2\). Hence \(\lambda_{n+1}-\lambda_n\to q_0\). Since the cap is strictly acute, \(\csc^2 s-q_0^2\ge c(\theta_*-s)\) on \(0<s<\theta_*\). Put \(\delta=\kappa_n^{-2/3}\). If half the mass is within distance \(\delta\) from the wall, the zero endpoint and Cauchy–Schwarz give derivative energy at least \(c/\delta^2\). Otherwise the excess potential costs at least \(c\kappa_n^2\delta\). It follows that \(\lambda_n-\kappa_n q_0\ge c'\kappa_n^{1/3}\) for large \(n\).

The full-sphere frequencies in the same angular sector belong to \(\beta+\mathbb Z\), since the eigenvalues of \(-\Delta_{S^{N-1}}+\beta^2\) are \((\ell+\beta)^2\), \(\ell\ge0\). There is a subsequence of \(n\) with \(\operatorname{dist}(\lambda_n,\beta+\mathbb Z)\ge\eta>0\). Otherwise the distance tends to zero; then the nearest grid points have consecutive integer differences tending to \(q_0\). This forces \(q_0\) to be an integer and the differences eventually equal \(q_0\), contradicting \(\lambda_n-\kappa_n q_0\to\infty\) because \(\kappa_n-n\) has a finite limit.

On this subsequence, fix any \(\theta_0>\pi-\theta_*\) below \(\pi\) and continue \(y_n\) by its ODE. We prove
\[
       \frac1{\lambda_n}\log |y_n(\theta_0)|\longrightarrow S_{\theta_*}(\theta_0).
       \tag{6}
\]
The upper bound is (5). For the lower, choose \(\theta_1>\pi-\theta_*\) much closer to the turning point than \(\theta_0\). Put \(V_n=\csc^2 s-(\lambda_n/\kappa_n)^2\), positive on \([\theta_1,\pi)\) for large \(n\). Let \(w_n\) be the form-domain solution there with values 1 at \(\theta_1\) and 0 at \(\pi\), obtained by minimizing \(\int (|w'|^2+\kappa_n^2 V_n w^2)\). The inverse-square end is permitted by Hardy's inequality. Positivity, convexity, and the endpoint values give \(0<w_n\le1\). Glue \(y_n\) up to \(\theta_1\) to \(y_n(\theta_1)w_n\) after \(\theta_1\). The resulting form-domain function \(f_n\) on \((0,\pi)\) has \(\|f_n\|_2\ge1\), and
\[
   (L_n-\lambda_n^2)f_n=D_n\delta_{\theta_1},\qquad
   D_n=y_n'(\theta_1)-y_n(\theta_1)w_n'(\theta_1) .
\]
Point evaluation has uniformly bounded norm on the form domain equipped with \((1+L_n)^{1/2}\), by the interval \(H^1\) supremum bound and positive potential. By the spectral gap just found,
\[
 \sup_{\Lambda\in\sigma(L_n)}
          \frac{\sqrt{1+\Lambda}}{|\Lambda-\lambda_n^2|}
 \le C_\eta .
\]
Indeed factor the denominator as \(|\sqrt\Lambda-\lambda_n|(\sqrt\Lambda+\lambda_n)\). Resolving the distributional equation by the spectral theorem now gives \(1\le\|f_n\|_2\le C|D_n|\), so the coefficient of a growing mode cannot be exponentially small.

More explicitly, on \([\theta_1,\pi)\),
\[
 y_n(s)=y_n(\theta_1)w_n(s)+D_n v_n(s),
 \qquad v_n(\theta_1)=0,\quad v_n'(\theta_1)=1,\quad
                       v_n''=\kappa_n^2 V_n v_n .
\]
The positive solution \(v_n\) has the matching lower exponential action \(\int_{\theta_1}^s\sqrt{V_n}\), uniformly on compact \(s>\theta_1\): start a fixed short segment to grow its value, then use constant-lower-potential comparison and \(\cosh u\ge e^u/2\) on a fine fixed partition. The cost of the start and the lower Riemann approximation is arbitrarily small in units of \(\kappa_n\). The \(w_n\) term is bounded by \(|y_n(\theta_1)|\), whose exponent divided by \(\lambda_n\) is at most \(S_{\theta_*}(\theta_1)+o(1)\). The growing term at \(\theta_0\) has exponent at least \(S_{\theta_*}(\theta_0)-S_{\theta_*}(\theta_1)-o(1)\). Taking \(\theta_1\) as close to the turning point as desired proves (6); for one sufficiently close fixed \(\theta_1\), the same domination implies that \(y_n(s)\) has the sign of \(D_n\) on a fixed small one-sided neighborhood of \(\theta_0\) for all large \(n\) of the subsequence.

Now at a frontier point \((t_0,\theta_0,\omega_0)\), use these modes with spherical harmonics \(Y_n(\omega)=\operatorname{Re}((\omega\cdot\omega_0)+i(\omega\cdot v))^n\), \(v\perp\omega_0\) a unit vector. They have supremum at most 1 and value 1 at \(\omega_0\). Use axial factors \(\cosh(\lambda_n(t-(t_-+t_+)/2))\). In the \(u\)-coordinates normalize each term, choosing its multiplier's sign, to have value \(+1\) at the frontier point. By (6), the magnitude of the multiplier is \(e^{-\lambda_n(t_+-t_-)/2+o(\lambda_n)}\), since \(S_{\theta_*}(\theta_0)=\min(t_0-t_-,t_+-t_0)\). The cap eigenfunction supremum bound, and then (5), give locally uniform convergence on the original cap and on (1). The series vanishes at the original wall, continuously on compact radial substrips. At fixed \((t_0,\omega_0)\) each term tends to \(1\) as \(\theta\uparrow\theta_0\), and all terms beyond a fixed index are nonnegative on a common one-sided neighborhood, by the preceding growing-mode domination. Fatou's lemma gives divergence of the sum there; the fixed positive factor \(e^{-\beta t_0}\) does not change it.

## 4. Variable collar and the homogeneous two-cone band

For Question 5 let \(\eta(t)=\arccos\phi(e^t)\), continuous on the closed interval, \(0<\eta(t)<\theta_*\). For the original one-wall collar we claim extension to
\[
 \eta(t)<\theta<\min\{2\theta_*-\eta(t),\ \pi-\theta_*\}
 \quad(t\in I).
 \tag{7}
\]
Given a target beyond the wall at \(t_0\) satisfying (7), take a fixed \(\theta_1>\eta(t_0)\) so close that the target angle is below \(2\theta_*-\theta_1\). Restrict to a small interval around \(t_0\) with \(\eta(t)<\theta_1\). Solve the bounded Dirichlet problem for \(\partial_t^2+\Delta_{S^{N-1}}-\beta^2\) on the **infinite** logarithmic strip in the fixed angular band \(\theta_1<\theta<\theta_*\): inner wall data are those of \(u\) at \(\theta_1\) times a compact time cutoff equal to one on a smaller interval around \(t_0\), outer data are zero. Bounded solutions with those continuous lateral values exist by Dirichlet exhaustion, the maximum principle with nonpositive zeroth coefficient, and local smooth-wall barriers. After undoing the radial weight this piece extends through the outer wall to \(2\theta_*-\theta_1\) by Gardiner–Render 2022 Theorem 2. The difference on the smaller time interval vanishes at both fixed angular walls, so the argument of §2 on the band extends it at least to \(\theta<\pi-\theta_*\) without time loss (the action is zero there). Add the pieces. These extensions glue over the original collar since any overlap beyond the wall connects back to its common original part at fixed \(t,\omega\) along an angular interval. This proves (7), hence the required continuous \(\psi(r)=\cos\bigl(\min\{2\theta_*-\arccos\phi(r),\pi-\theta_*\}\bigr)\) on \([1,b]\). Its range is strictly between \(-1\) and \(\alpha\), including endpoints. No assertion of sharpness for the variable band is made.

Finally, on any fixed band \(0<\theta_1<\theta<\theta_*<\pi\) with both walls zero and **all** \(t\in\mathbb R\), use the same fixed-band expansion. On any compact angular interval in \((0,\pi)\) the two-direction transfer of §2 costs at most \(e^{C\lambda}\) times a polynomial. For \(n\ge1\) this follows directly from \(\lambda\ge\kappa_n\) by Rayleigh and bounded \(\csc^2\theta\) on the chosen interval, regardless of acuteness; \(n=0\) is again fixed-potential. The time slices in (4) can be placed arbitrarily far on both sides of any desired compact time interval, so their exponential decay defeats the transfer loss. Local uniform convergence proves harmonic extension to every \(0<\theta<\pi\) and all radii. This is the two-wall assertion of Question 6, even for an arbitrary fixed two-cone band away from the axis.
