# A nonlinear isometric sphere embedding into a uniformly convex six-dimensional space

Research manuscript, 18 December 2026. A counterexample to the strict-convexity implication of Cabello Sánchez's into-sphere conjecture.

[Javier Cabello Sánchez, *A reflection on Tingley's problem and some applications*, Conjecture 4.13](https://dehesa.unex.es/bitstreams/f9f934be-5671-414d-b8b9-8cb866ca9982/download#page=14) asks whether a normed space \(X\) is strictly convex if and only if every isometric embedding of an arbitrary normed unit sphere \(S_Y\) into \(S_X\) extends linearly. We disprove the implication from strict convexity: there is a uniformly convex real norm on \(\mathbb R^6\) for which
\[
             e^{i\theta}\longmapsto f(e^{i\theta})
                =(e^{i\theta},e^{3i\theta},e^{5i\theta})\in\mathbb C^3
\tag{1}
\]
is an isometric embedding of the Euclidean unit circle into the target's unit sphere. It is odd and does not extend to a real-linear map. Both spheres have their **chord metric**, not a length or path metric. The target image is not surjective, so this does not conflict with the [general 2026 solution to the surjective Tingley problem](https://github.com/openai/math/tree/main/preprints/A-positive-solution-to-Tingleys-problem-September-23-2026).

The preceding Remark 4.12 of the source gives a nonlinear example in a target that is not strictly convex. It does not cover the present example. Focused searches for Conjecture 4.13, nonlinear strictly convex target sphere embeddings and the normalized harmonic chord mechanism found no exact prior claim; this is not a certification of priority.

## 1. The compact chord surface and its exposing functionals

For two distinct source points \(e^{i(m+\delta)},e^{i(m-\delta)}\), first take \(0<\delta\le\pi/2\). Put \(u=\sin^2\delta\). The image difference divided by the original distance \(2\sin\delta\) is
\[
 d(m,u)=\left( i e^{im},\ i e^{3im}(3-4u),\
                  i e^{5im}(5-20u+16u^2)\right).
\tag{2}
\]
Every normalized oriented chord is of this form, because we may choose the shorter source arc and \(d(m+\pi,u)=-d(m,u)\) accounts for the reverse. We include \(u=0\) by continuity. Let \(\Gamma\) be this compact centrally symmetric surface for \(m\in\mathbb R/2\pi\mathbb Z,\ u\in[0,1]\).

For a parameter \(p=(m_0,u_0)\), put \(d_p=d(m_0,u_0)\) and \(\epsilon=1/256\). Define a real linear functional \(\ell_p\) on \(\mathbb C^3\) by prescribing its action on the curve:
\[
 \ell_p(f(e^{i\theta}))=h_{u_0}(\sin(\theta-m_0)),\qquad
 h_{u_0}(s)=s-\epsilon s(s^2-u_0)^2.
\]
Such a functional exists and varies continuously with \(p\), because \(\sin^3\beta=(3\sin\beta-\sin3\beta)/4\) and \(\sin^5\beta=(10\sin\beta-5\sin3\beta+\sin5\beta)/16\), and the three sine terms with shifted phases are real linear coordinate functionals.

Write \(c=\cos(m-m_0)\), \(A=(1-u)(1-c^2)\), \(D=uc^2\). Expanding the chord difference for \(h_{u_0}\) gives
\[
 \ell_p(d(m,u))=c-\epsilon R(c,u,u_0),\quad
 R=c[5A^2+10AD+D^2-2u_0(3A+D)+u_0^2].
\tag{3}
\]
Indeed the two arguments of \(h_{u_0}\) are \(a\pm b\) with \(a=\sqrt{1-u}\sin(m-m_0)\), \(b=\sqrt u\,c\); expand the odd differences and divide by \(2\sqrt u\). Formula (3) also holds at \(u=0\) by continuity. At \(c=1\), \(R(1,u,u_0)=(u-u_0)^2\). For \(c\in[-1,1]\) and \(u,u_0\in[0,1]\), the bracket has absolute value at most 25, and the absolute derivative of the bracket in \(c\) is at most 80 using \(0\le A,D\le1\) and \(|\partial_c A|,|\partial_c D|\le2\). Hence \(|\partial_c R|\le105\). It follows that
\[
 1-\ell_p(d(m,u))
       \ge \tfrac12(1-c)+\epsilon(u-u_0)^2. \tag{4}
\]
In particular \(\ell_p(d_p)=1\) and \(|\ell_p|\le1\) on \(\Gamma\) by its central symmetry. The bound is a quadratic exposure, not merely a supporting inequality.

## 2. Uniform ellipsoidal rounding and the sphere isometry

Use the ordinary real Euclidean norm \(|\cdot|_2\) on \(\mathbb C^3\). From (2), \(|d_p|_2^2\le35\), and for \(d_q=d(m,u)\) we have
\[
 |d_q-d_p|_2\le 27|e^{im}-e^{im_0}|+21|u-u_0|.
\]
Here \(|e^{ilm}-e^{ilm_0}|\le l|e^{im}-e^{im_0}|\) for \(l=1,3,5\); the \(u\)-polynomials for \(l=3,5\) have absolute values bounded by \(3,5\) and derivative bounds \(4,20\). Squaring and using (4) gives
\[
 |d_q-d_p|_2^2\le 2916(1-c)+882(u-u_0)^2
     \le225792\,\big(1-\ell_p(d_q)\big). \tag{5}
\]
If \(\ell_p(d_q)<0\), first replace \(d_q\) by \(-d_q\) in (5). Writing \(a=|\ell_p(d_q)|\in[0,1]\), this yields
\[
 |d_q-\ell_p(d_q)d_p|_2^2
      \le 451654(1-a),
\]
by the triangle inequality squared with two summands, the bound \(|d_p|_2^2\le35\), and \((1-a)^2\le1-a\).

For \(\tau=1/500000\) define
\[
 Q_p(z)=\ell_p(z)^2+\tau\,|z-\ell_p(z)d_p|_2^2,\qquad
                    \|z\|_*=\sup_p\sqrt{Q_p(z)} .
\]
Each \(Q_p\) is positive definite as a real quadratic form, and the family is uniformly bounded above and below by positive multiples of \(|z|_2^2\): for the lower bound, for example, \(|z|_2^2\le(2/\tau+70)Q_p(z)\). Thus the supremum is an equivalent norm, and it is uniformly convex. Indeed if \(\|z_1\|_*=\|z_2\|_*=1\), the quadratic midpoint identity shows
\[
 Q_p\big((z_1+z_2)/2\big)
   =\tfrac12\big(Q_p(z_1)+Q_p(z_2)\big)-\tfrac14 Q_p(z_1-z_2)
   \le1-c_0 |z_1-z_2|_2^2
\]
uniformly in \(p\), for \(c_0>0\). Taking the supremum and using equivalence of norms gives the usual uniform convexity modulus (indeed of quadratic power type).

For any \(d_q\in\Gamma\), the preceding estimates give \(Q_p(d_q)\le a^2+(1-a)\le1\) for every \(p\); taking \(p=q\) gives equality. Thus every normalized chord (2) has norm exactly 1, so (1) preserves all source distances. At \(u=1\) these chords are the points of the curve itself (the differences at antipodal pairs divided by 2). Hence \(f(e^{i\theta})\) is on the norm-one sphere. A real-linear map on \(\mathbb R^2\) restricted to the unit circle has only first frequencies in every real component, unlike the third and fifth coordinates of \(f\). This proves the asserted nonlinear isometric sphere embedding and refutes the stated conjecture. \(\square\)
