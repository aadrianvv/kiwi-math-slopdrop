# Failure of interior \(C^2\) for the clamped biharmonic obstacle with smooth data in every dimension \(n\ge3\)

Research draft. Proposed proof, pending independent review.

## Statement

Let \(B\) be the unit ball in \(\mathbb R^n\). For \(\psi\in C^\infty(\overline B)\), negative near \(\partial B\), write \(u_\psi\) for the minimizer of
\[
        \int_B|\Delta u|^2\,dx,\qquad
        u\in W^{2,2}_0(B),\quad u\ge\psi\ {\rm a.e.}                 \tag{1}
\]
**Theorem.** In each \(n\ge3\) there exists such a smooth obstacle for which \(u_\psi\) is not \(C^2\) in any neighborhood of the origin. The origin is an interior free-boundary point.

This is the classical clamped plate obstacle problem. [Caffarelli and Friedman (1979)](https://numdam.org/item/ASNSP_1979_4_6_1_151_0.pdf) prove \(C^2\) in dimension two (Theorem 6.4); their §7 failure of a uniform Hessian modulus does not itself give a non-\(C^2\) solution. See also [Danielli and Haj Ali, §3](https://arxiv.org/pdf/2211.09311#page=8) for the classical interior \(C^{1,1}\) bound. [Caffarelli–Friedman–Torelli (1982), §4](https://msp.org/pjm/1982/103-2/pjm-v103-n2-p08-p.pdf#page=9) give a non-\(C^2\) example with **two** obstacles; that constraint is different from (1). Our result concerns a **variable smooth obstacle**, not the special problem of zero obstacle and arbitrary boundary data studied, for instance, in [Aleksanyan, pp. 2–3](https://arxiv.org/pdf/1603.06819#page=2). Subtracting the obstacle generally introduces a nonzero smooth forcing.

## 1. Stability and the reaction

The admissible set is nonempty, convex and closed in the Hilbert space with equivalent norm \(\|\Delta u\|_2\); projection gives existence and uniqueness. The variational inequality is
\[
          \int_B \Delta u\,\Delta(v-u)\ge0
                      \quad(v\text{ admissible}).                   \tag{2}
\]
Thus \(\tau=\Delta^2 u\) is a nonnegative measure. We use the classical local bound \(\Delta u\in L^\infty_{\rm loc}\) ([Caffarelli–Friedman, Theorem 3.1](https://numdam.org/item/ASNSP_1979_4_6_1_151_0.pdf#page=8)); interior Poisson regularity in particular gives a continuous representative. The pointwise inequality holds everywhere, and by two-sided tests the support of \(\tau\) lies in \(\{u=\psi\}\). The solution is biharmonic and smooth off the support.

We vary the obstacle only inside a fixed compact subset of \(B\). Uniform convergence of the obstacles implies strong \(W^{2,2}\) convergence of the minimizers. Indeed adding the uniform error times a fixed nonnegative compactly supported smooth cutoff equal to one on that subset makes the limiting minimizer feasible for each approximating problem. This gives the upper energy bound. Weak compactness, closedness of the limiting inequality and lower semicontinuity identify all weak limits and yield convergence of norms. In particular \(\tau\) varies continuously on fixed smooth compactly supported tests.

If a compact subball is strictly free in the limiting problem, then convergence is smooth on its interior. Here one must not use \(W^{2,2}\hookrightarrow C^0\) in high dimensions. To see the required lower slack, \(\Delta u_j\) is subharmonic and uniformly bounded in \(L^2\); hence it is uniformly bounded **above** on every compact subdomain by the subharmonic mean inequality. Subtracting a fixed positive multiple of \(|x|^2\) makes the \(u_j\) superharmonic there. Thus
\[
             u_j(x)\ge \fint_{B_s(x)}u_j-C s^2
\]
uniformly for small \(s\) on compact subsets. For fixed \(s\) the averages converge uniformly to those of \(u\) by \(L^2\) convergence. Uniform continuity of \(u\) on compact subsets then gives \(u_j\ge u-o(1)\) locally uniformly in this one-sided sense. Consequently every compact region with positive limiting gap stays free, and interior biharmonic estimates give all fixed \(C^k\) convergences on smaller regions.

## 2. A codimension-two set cannot carry reaction

Write \(x=(x',z)\in\mathbb R^2\times\mathbb R^{n-2}\), \(P=\{x'=0\}\). For \(0<s<1/2\) and \(r=|x'|\) use a smooth cutoff
\[
 \chi_s(r)=\eta\left(\frac{\log(r/s^2)}{|\log s|}\right)
\]
extended by one at zero, where \(0\le\eta\le1\) is smooth, equal to one up to 0 and zero from 1 onwards. The support has radius \(s\), and on \(s^2<r<s\) the two-dimensional radial Laplacian equals \(\eta''/(r^2|\log s|^2)\). Thus on the transverse plane
\[
  \|\chi_s\|_1=O(s^2),\quad
  \|\nabla\chi_s\|_1=O(s/|\log s|),\quad
  \|\Delta\chi_s\|_1=O(1/|\log s|).
\]
For any nonnegative \(\phi\in C^\infty_c(B)\), it follows that
\(\int \phi\chi_s\,d\tau=\int\Delta u\,\Delta(\phi\chi_s)\to0\)
using the local bound on \(\Delta u\). Hence \(\tau(P\cap B)=0\).

## 3. Bumps and resets

All obstacles below are invariant under rotations of \(x'\), so uniqueness gives the same symmetry for their minimizers. Choose an initial obstacle
\[
             \psi_0=-|x'|^2-\theta(|x|^2)
\]
where \(\theta\) is smooth nonnegative, vanishes on a central ball and is positive near the boundary. Its solution is \(u_0=0\). At each stage \(j\) we have on a ball \(B_{r_j}\) centered at zero
\[
       \Delta^2 u_j=0,\qquad \psi_j=u_j-|x'|^2                         \tag{3}
\]
where \(u_j=u_{\psi_j}\). Choose \(0<r_{j+1}<r_j/8\).

Choose a ball \(D_j\) with center on \(P\) and closure in \(B_{r_j}\setminus\overline B_{r_j/2}\), possible because \(n\ge3\). Let \(b_j\ge0\) be a smooth symmetric bump supported in \(D_j\) and positive at its center. Fix smooth symmetric cutoffs \(0\le\zeta_j,\xi_j\le1\) supported respectively in \(B_{r_j/2},B_{r_j/4}\) and equal to one respectively on \(B_{r_j/3},B_{r_{j+1}}\).

First lower the obstacle by \(\lambda_j\zeta_j\) with \(\lambda_j>0\) as small as desired. This does not affect the solution: for any relaxed competitor \(v\), apply (2) to \(v+\lambda_j\zeta_j\) and use (3). Now raise the lowered obstacle to
\[
                  \widehat\psi_t=\psi_j-\lambda_j\zeta_j+t b_j,
                   \qquad t>0.
\]
Let the new solution and reaction be \(\widehat u_t,\widehat\tau_t\). The old solution is excluded since the strict violation at the center holds in a neighborhood by continuity. Hence the new minimum energy is strictly larger by uniqueness for the lowered problem. We must have \(\widehat\tau_t(b_j)>0\): otherwise use \(u_j+t b_j\) as a competitor in (2) for the new problem. This would give \(\int\Delta\widehat u_t\,\Delta(u_j-\widehat u_t)\ge0\), forcing the old energy to be at least the new one by convexity, a contradiction. Since there is no mass on \(P\), some smooth nonnegative \(\varphi_j\) compactly supported in \(D_j\setminus P\) has \(\widehat\tau_t(\varphi_j)>0\).

As \(t\downarrow0\) with \(\lambda_j\) fixed, the limiting solution \(u_j\) clears the lowered obstacle by at least \(\lambda_j\) throughout \(B_{r_j/3}\). By §1, on \(\overline B_{r_j/4}\) the new solutions are eventually free and converge in every fixed \(C^k\) norm. For such small \(t\), reset the obstacle:
\[
        \psi_{j+1}=\widehat\psi_t+
                 \xi_j(\widehat u_t-|x'|^2-\widehat\psi_t).
\]
On the support of \(\xi_j\) the bracket equals \(\lambda_j+\widehat u_t-u_j>0\) for small \(t\). This reset tightens the obstacle and still allows \(\widehat u_t\); therefore \(u_{j+1}=\widehat u_t\), (3) holds on the new ball, and the positive reaction test \(\varphi_j\) is retained.

## 4. The smooth limit

The total change at step \(j\) is
\[
          \lambda_j(\xi_j-\zeta_j)+t b_j+\xi_j(\widehat u_t-u_j).
\]
For fixed radii and cutoffs make the first term arbitrarily small in \(C^{j+2}\) by choosing \(\lambda_j\) first; then make the other terms arbitrarily small in this norm by choosing \(t\) via the smooth convergence in §3. Require the norm of each step to be less than \(2^{-j}\); the limit \(\psi_\infty\) is smooth and unchanged near the boundary.

At each attained stage \(j\), choose \(\sigma_j>0\) such that within uniform distance \(\sigma_j\) of \(\psi_j\), among these compactly supported changes, the preceding finitely many strict reaction tests remain positive and
\[
 \|(u_\psi-\psi)-(u_j-\psi_j)\|_{L^2(B)}
                     <2^{-j}r_j^{n/2+2}.
\]
This is possible by §1. Also require at step \(m\to m+1\) a uniform change of size less than \(\min_{0\le j\le m}2^{-(m-j+2)}\sigma_j\). The total future change after stage \(j\) is then at most \(\sigma_j/2\).

For \(h=u_{\psi_\infty}-\psi_\infty\), the positive tests force off-axis contacts in all \(D_j\), tending to zero; thus \(h(0)=0\). By the \(L^2\) tolerances and (3),
\[
                  r_j^{-2} h(r_j x)\to |x'|^2
                              \quad\text{in }L^2(B).
\]
In particular there are free points arbitrarily near zero. If \(h\) were \(C^2\) in a neighborhood of zero, its minimum at zero and its Taylor expansion would force \(D^2_{x'x'}h(0)=2I_2\). On a smaller ball this transverse Hessian would be at least \(I_2\). Rotational symmetry gives \(D_{x'}h(0,z)=0\); hence there \(h(x',z)\ge h(0,z)+|x'|^2/2\), contradicting the off-axis contacts. This proves the theorem. \(\square\)
