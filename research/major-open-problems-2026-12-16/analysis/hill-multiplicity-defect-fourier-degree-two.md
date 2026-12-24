# Sharp Fourier-degree threshold for a periodic Hill multiplicity defect

Research proof, 17 December 2026. The Fourier obstruction, Volterra expansion and crossing have been independently checked.

**Theorem.** Among complex trigonometric-polynomial potentials of period \(2\pi\), the least Fourier degree for which a periodic or antiperiodic Hill eigenvalue of geometric multiplicity \(2\) can have algebraic multiplicity larger than \(2\) is **two**. The degree-two witness can be taken \(\mathcal{PT}\)-symmetric up to translation and real analytic (indeed entire). One such potential is
\[
 q_a(x)=-ia\cos x-a^2\sin^2 x,\qquad
 2a\in(\pi/2,\pi),\qquad \int_0^{\pi/2}\cos(2a\cos x)\,dx=0.
 \tag{1}
\]
The root in this interval is unique. At its periodic eigenvalue \(0\) the algebraic multiplicity is exactly three and both immovable Dirichlet and Neumann multiplicities are exactly one. This yields a simple crossing of a fixed simple level and a moving double level in the same analytic two-harmonic family (§4).

Here Fourier degree means the largest \(|k|\) with nonzero coefficient at \(e^{ikx}\), and \(-y''+qy=\lambda y\). For a base point \(b\), let \(M_b(\lambda)\) be the monodromy in physical initial coordinates \((y(b),y'(b))\), with determinant one. The trace \(\Delta(\lambda)\) is independent of \(b\). As in [Weikard's 2015 AIM question](https://nsa.fjfi.cvut.cz/problems/04_AIM_2015/2015-27/2015-27_AIM_Weikard.pdf), \(d(\lambda)=\operatorname{ord}_\lambda(\Delta^2-4)\) at a periodic or antiperiodic eigenvalue is its algebraic multiplicity; the two immovable separated multiplicities are the minima over \(b\) of the vanishing orders of \(M_{b,12}\) and \(M_{b,21}\). The original unrestricted existence question has an earlier positive example, [Chen–Lin, Proc. AMS, 2018](https://doi.org/10.1090/proc/14003), with \(d=1+2p_i\) and \(p_i\ge1\). The claims here are the sharp trigonometric complexity, the specific two-harmonic witness, and its elementary local parameter behavior, not a first answer to that question.

## 1. No defect in degree zero or one

A constant potential gives a shifted free periodic operator, diagonal in the Fourier basis, with no such defect. Write a degree-one potential as \(c+A e^{ix}+B e^{-ix}\). For periodic or antiperiodic eigenfunctions the Fourier coefficients are square summable on the corresponding ordered lattice \(n\in\mathbb Z\) or \(\mathbb Z+\tfrac12\), and satisfy
\[
 B u_{n+1}+(n^2+c-\lambda)u_n+A u_{n-1}=0 .
\]
When \(AB\ne0\), two square-summable solutions \(u,v\) have discrete Wronskian \(W_n=u_n v_{n+1}-u_{n+1}v_n=(A/B)W_{n-1}\), which tends to zero at both ends. A nonzero geometric sequence cannot do this. Vanishing Wronskian and two-way recurrence therefore imply proportionality. If only \(A\ne0\), then backward iteration outside the finite set of roots of \(n^2+c-\lambda\) forces all sufficiently negative coefficients to be zero: a nonzero coefficient there would grow by factors at least two at every backward step. A first nonzero coefficient can occur only at a root. It must occur at the largest root, since otherwise forward iteration up to the next root gives a nonzero predecessor there, contradicting the recurrence. Only one coefficient is then free, so geometric multiplicity is again at most one. For only \(B\ne0\), reverse the index. This rules out degree one without any sign, phase or symmetry restriction.

## 2. A nonvanishing signed moment from a simple closed curve

Set \(\vartheta=2a\). The integral in (1) is positive at \(\vartheta=\pi/2\), and strictly decreasing for \(\vartheta\in(\pi/2,\pi)\) by differentiation under the integral. At \(\pi\), substitute \(s=\cos x\) and pair \(s\) and \(1-s\) on \([0,1/2]\): \(\cos(\pi(1-s))=-\cos(\pi s)\), while the weight \(1/\sqrt{1-s^2}\) is strictly increasing, so the integral is negative. This proves the claimed root existence, uniqueness, and simplicity (equivalently, it is the first positive \(J_0\) zero).

Put
\[
 y_1=e^{ia\cos x},\quad f=y_1^{-2},\quad g=1/f=\overline f,\quad F(x)=\int_0^x f(t)\,dt,\quad y_2=y_1 F.
\]
At this parameter \(\int_0^{\pi} f=0\): the imaginary integrand cancels under \(x\mapsto\pi-x\), and the real integral is twice that in (1). Also \(f(x+\pi)=\overline{f(x)}\), so \(\int_0^{2\pi} f=\int_0^{2\pi}g=0\). The functions \(y_1,y_2\) solve the equation at \(\lambda=0\) by reduction of order with Wronskian one, and are both periodic. They are respectively even and odd.

We show
\[
 U:=\int_0^{2\pi}y_2(x)^2\,dx
   = \int_0^{2\pi} F(x)^2\,d\overline{F(x)}<0 .                       \tag{2}
\]
Let \(F(x)=X(x)+iY(x)\). On \(0<x<\pi/2\), \(Y'(x)=-\sin(\vartheta\cos x)<0\). Also \(X'\) changes sign exactly once from negative to positive and \(X(0)=X(\pi/2)=0\), so \(X(x)<0\) there. On the other half of \([0,\pi]\) one has \(F(\pi-x)=-\overline{F(x)}\). Thus the first half-period traces a simple closed curve, down its left side and up its right side, oriented counterclockwise, bounding a positive-area domain \(D\) below the real axis. Green's theorem gives
\[
 \operatorname{Re}\int_0^\pi F(x)^2\,d\overline{F(x)}
   =\operatorname{Re}\left(-4i\int_D (X+iY)\,dX\,dY\right)
   =4\int_D Y\,dX\,dY<0 .
\]
The second half-period is the conjugate curve \(F(x+\pi)=\overline{F(x)}\), hence doubles the real part, which proves (2). In particular this is a sign proof, not a numerical assessment of a special function.

## 3. Exact cubic vanishing and the immovable multiplicities

Write \(X_0(x)=\bigl(\begin{smallmatrix}y_1&y_2\\y_1'&y_2'\end{smallmatrix}\bigr)(x)\) with determinant one. After the change of frame by \(X_0\), the transfer from \(0\) to \(2\pi\) is
\[
 P(\lambda)=I+\lambda N+\lambda^2 K+O(\lambda^3),
 \qquad
 L(x)=g(x)\begin{pmatrix}F(x)&F(x)^2\\-1&-F(x)\end{pmatrix},\qquad
 N=\int_0^{2\pi} L(x)\,dx,\quad
 K=\int_{0<y<x<2\pi} L(x)L(y)\,dx\,dy.
 \tag{3}
\]
Indeed the parameter-dependent first-order system has perturbation \(-\lambda\) in its lower-left entry, which conjugates by \(X_0(x)\) to \(\lambda L(x)\). The expansion is the usual uniformly convergent ordered Volterra series. \(\int g=0\), \(\int gF=0\) by parity and periodicity, and (2) give \(N=\bigl(\begin{smallmatrix}0&U\\0&0\end{smallmatrix}\bigr)\). For \(G(x)=\int_0^x g=\overline{F(x)}\), with both endpoints zero, the next coefficient satisfies
\[
 K_{21}=\iint_{y<x}g(x)g(y)(F(x)-F(y))\,dx\,dy
       =2\int_0^{2\pi}gFG
       =-\int_0^{2\pi} fG^2=-\overline U.
\]
The third equality integrates \(F(G^2)'\) by parts. Since \(\det P=1\) and it is conjugate to the physical monodromy, it follows that
\[
 \Delta(\lambda)-2=-\det(P(\lambda)-I)=-|U|^2\lambda^3+O(\lambda^4).
 \tag{4}
\]
Thus \(d(0)=3\) and geometric multiplicity is two. Changing the base point in (3) does not change \(N\) in the \(X_0\) frame, since \(L\) is periodic and only its integral determines \(N\). In physical coordinates at \(b\),
\[
 M_b'(0)=X_0(b)NX_0(b)^{-1}
 = U\begin{pmatrix}
  -y_1(b)y_1'(b)&y_1(b)^2\\ -y_1'(b)^2&y_1'(b)y_1(b)
 \end{pmatrix}.
\]
So the Dirichlet order is one at every \(b\), and the Neumann order is one at any \(b\) with \(y_1'(b)\ne0\). All base points have both off-diagonal entries zero at \(\lambda=0\); taking minima gives \(p_i(0)=r_i(0)=1\). Finally \(q_a(x+\pi/2)=ia\sin x-a^2\cos^2x\) has \(\mathcal{PT}\) symmetry \(\tilde q(-x)=\overline{\tilde q(x)}\) and uses both harmonics. This proves sharpness.

As a direct dispersion consequence of (4), for a small nonzero Bloch angle \(\eta\) the three eigenvalues converging to zero have leading terms \(\omega^j|U|^{-2/3}|\eta|^{2/3}+O(|\eta|^{4/3})\), \(j=0,1,2\), \(\omega=e^{2\pi i/3}\). This follows by the analytic coordinate \(\lambda(1+O(\lambda))\) that normalizes the right side of (4) to a pure cube, applied to \(\Delta=2\cos\eta\).

## 4. Parameter crossing in the same two-harmonic family

Write \(a_*\) for the value in (1), and allow \(a\) to vary locally near it. The even solution \(y_1=e^{ia\cos x}\) gives a zero periodic eigenvalue for every \(a\). With \(W=y_1'/y_1\), let \(A=\partial_x-W\), \(B=-\partial_x-W\), and \(S\) be translation by \(\pi\) on periodic functions. Then \(H_a=BA\), \(AB=SH_aS\), \(SAS=-B\), and hence \(C=SA\) commutes with \(H_a\), satisfies \(C^2=-H_a\), and anticommutes with reflection \(R:y(x)\mapsto y(-x)\). These statements follow since \(W(x+\pi)=-W(x)\) and \(W\) is odd, and \(S^2=1\) on periodic functions. In particular any nonzero odd periodic eigenvalue also has an independent even eigenfunction \(Cy\).

Odd periodic eigenvalues of this even \(2\pi\)-periodic equation are exactly Dirichlet eigenvalues on \([0,\pi]\), by odd reflection at both endpoints. Let \(s_a(\pi,\lambda)\) be the initial-data \((0,1)\) Dirichlet characteristic for this interval. At \(\lambda=0\) it equals \(\tfrac12 I(a)\), where \(I(a)=\int_0^{2\pi}e^{-2ia\cos x}\,dx\), by the same reduction-of-order formula and \(y_1(0)y_1(\pi)=1\). At \(a=a_*\), \(F(\pi)=0\), and the first-order calculation of (3) on the half interval gives \(\partial_\lambda s_{a_*}(\pi,0)=U/2\) (the two half-interval values of the integral of \(y_2^2\) agree because (2) on the first half is real by the reflection symmetry of the domain \(D\) about \(X=0\)). The implicit function theorem supplies a local odd eigenvalue \(\Lambda(a)\) with \(\Lambda(a_*)=0\), \(\Lambda'(a_*)=-I'(a_*)/U\ne0\). For all nearby \(a\ne a_*\), it is nonzero and the intertwiner \(C\) makes it geometric double. By (4) and Rouché, there are exactly three periodic eigenvalues counted with multiplicity in a fixed small disk about zero for nearby \(a\). Thus away from \(a_*\) this is exactly a simple fixed zero and a double semisimple level \(\Lambda(a)\); at \(a_*\) the two meet with the stated geometric and algebraic multiplicities.

## Prior and scope

[Djakov–Mityagin (2005)](https://doi.org/10.1016/j.jat.2005.03.004) study the two-cosine Whittaker–Hill family, with a main theorem for real coefficients. Their §5 discusses the complex continuation and exhibits several double *algebraic* levels of geometric multiplicity one, explicitly separating algebraic from geometric multiplicity. For comparison, scaling \(x=2t\) identifies (1), up to a constant energy shift, with their coupling parameters \(t=1\) and \(\alpha=ia\) in (5.1). The same potential family up to scale and additive constant is also the \(M=1\) case of the periodic \(\mathcal{PT}\)-invariant family in [Khare–Mandal, §III, equation (3.2)](https://arxiv.org/abs/1112.3767) at the unperturbed \(l=0\) limit. The elementary mode and periodic Darboux structure are not claimed as new. Our even zero mode is its elementary exponential mode, and the defect is a collision with the odd tail sector. The unrestricted 2015 AIM existence question is already answered by Chen–Lin as above; their construction concerns finite-gap elliptic potentials, not the sharp trigonometric complexity shown here. The degree-one no-coexistence argument also reflects the classical Mathieu no-coexistence theorem, and is included to cover arbitrary complex coefficients (including the one-sided degeneracies) directly. Targeted searches on the exact \(J_0\) point, periodic algebraic triple multiplicity, geometric coexistence and two-harmonic/Whittaker–Hill spectral branching found no exact prior for this two-harmonic triple level. No global classification of complex two-harmonic potentials is claimed.
