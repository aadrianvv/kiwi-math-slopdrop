# Nonlinear isometric unit-sphere embeddings for every real Hilbert source

Research manuscript, 18 December 2026. General mechanism behind the [six-dimensional counterexample](cabello-into-sphere-strict-convexity-counterexample.md) to [Cabello Sánchez, Conjecture 4.13](https://arxiv.org/pdf/1810.02461#page=20); this is one same-package generalization, not a second conjecture.

**Theorem.** For every real Hilbert space \(H\) with \(\dim H\ge2\), whether finite- or infinite-dimensional, there is an equivalent uniformly convex norm of quadratic modulus on the real Hilbert tensor sum
\[
 E=H\oplus H^{\otimes 3}\oplus H^{\otimes5}
\]
such that \(F(x)=(x,x^{\otimes3},x^{\otimes5})\) restricts to a nonlinear isometric embedding \(S_H\to S_E\). Tensor products are Hilbert tensor products. One can use symmetric tensor spaces or the closed linear span of the image instead. In the finite-dimensional case the simpler quantitative six-dimensional example already handles the literal conjecture.

## 1. Normalize the chords and define supports

A normalized chord of \(F\) is parameterized by a unit vector \(v\), a vector \(a\perp v\), and \(u=1-\|a\|^2\in(0,1]\): set \(x_\pm=a\pm\sqrt u\,v\) and
\[
 d(v,a)=\frac{F(x_+)-F(x_-)}{2\sqrt u}.
\]
These are all normalized chords, by taking \(a\) to be the source midpoint and \(v\) its directed chord direction. Include \(u=0\) by polynomial continuation. Indeed, after subtracting and dividing, the tensor entries contain only terms with even powers of \(a\), powers of \(v\) and powers of \(u\), with all coefficients fixed. In particular \(d\) is a fixed polynomial expression in \(v,u,a\otimes a\). The set of all these chords is centrally symmetric under \(v\mapsto-v\), and invariant under \(a\mapsto-a\). Also \(\|d(v,a)\|_E\le\sqrt{35}\), since the \(k\)-fold Hilbert tensor power difference of unit vectors is at most \(k\) times their difference by telescoping, for \(k=1,3,5\). This extends at \(u=0\).

Fix \(p=(v_0,a_0)\), with \(u_0=1-\|a_0\|^2\), and let \(\Pi\) be the orthogonal projection onto \(\operatorname{span}\{v_0,a_0\}^{\perp}\). Set \(\epsilon=1/256\). A bounded real linear functional \(\ell_p\) on \(E\) can be prescribed on the image of unit \(x\) by
\[
 \ell_p(F(x))=
 \langle v_0,x\rangle
 -\epsilon\langle v_0,x\rangle
   \left[(\langle v_0,x\rangle^2-u_0)^2+\|\Pi x\|^2\right].
\tag{1}
\]
For the potentially infinite-dimensional last term, use on the unit sphere
\(\|\Pi x\|^2=1-\langle v_0,x\rangle^2-\langle e_0,x\rangle^2\) with \(e_0=a_0/\|a_0\|\) if \(a_0\ne0\), omitting the last square if \(a_0=0\). Thus (1) uses finitely many degree-one, degree-three and degree-five tensor coordinate functionals with universal norm bounds; no trace functional on an infinite Hilbert tensor product is being used.

## 2. A uniform quadratic exposure

For \(q=(v,a)\), put \(c=\langle v_0,v\rangle\), \(A=\langle v_0,a\rangle^2\) and \(D=uc^2\). Expand the odd differences in (1) as in the six-dimensional model. The scalar polynomial term contributes
\[
 R=c[5A^2+10AD+D^2-2u_0(3A+D)+u_0^2].
\]
The extra projection term contributes
\[
 J=c(\|\Pi a\|^2+u\|\Pi v\|^2)
       +2\langle v_0,a\rangle\langle\Pi a,\Pi v\rangle.
\]
Consequently \(\ell_p(d(v,a))=c-\epsilon(R+J)\), including \(u=0\) by continuation. Since \(a\perp v\), \(A\le1-c^2\le2(1-c)\); similarly \(|D-u|\le2(1-c)\). The bracket in \(R\) has absolute value at most 25, and its derivatives in \(A,D\) are bounded by \(26,14\) on the unit parameter cubes. Its value at \(A=0,D=u\) is \((u-u_0)^2\). Hence \(|R-(u-u_0)^2|\le105(1-c)\). For \(J\), \(\|\Pi v\|\le\|v-v_0\|\), \(|\langle v_0,a\rangle|\le\|v-v_0\|\), and \(\|v-v_0\|^2=2(1-c)\); subtracting \(\|\Pi a\|^2\) from the displayed formula gives \(|J-\|\Pi a\|^2|\le7(1-c)\). Therefore
\[
 1-\ell_p(d(v,a))
    \ge \tfrac12(1-c)+\epsilon(u-u_0)^2+\epsilon\|\Pi a\|^2. \tag{2}
\]
In particular equality at \(q=p\) gives \(\ell_p(d_p)=1\), and central symmetry shows \(|\ell_p(d_q)|\le1\) for all \(p,q\).

The right side of (2) controls the square of the Hilbert distance between the two normalized chords, up to a universal constant. In fact the bounded polynomial expression for \(d\) above is Lipschitz on the unit ranges of \(v,u,a\otimes a\): telescope each finite tensor product. If \(a_0\ne0\), write \(a=\gamma e_0+b\) with \(b\perp e_0\). Then
\[
 \|b\|\le\|v-v_0\|+\|\Pi a\|,\qquad
 |\gamma^2-\|a_0\|^2|\le|u-u_0|+\|b\|^2.
\]
Expanding \(a\otimes a\) in \(b\) yields
\[
 \|a\otimes a-a_0\otimes a_0\|
     \le4\|b\|+|u-u_0|.
\]
If \(a_0=0\), the left side is \(1-u=|u-u_0|\) directly. The claimed bound follows, with no inverse power of \(\|a_0\|\) and thus uniformly at the antipodal chords:
\[
 \|d_q-d_p\|_E^2\le C\,(1-\ell_p(d_q)).
\tag{3}
\]

## 3. An equivalent uniformly convex norm

For sufficiently small fixed \(\tau>0\) let
\[
 Q_p(z)=\ell_p(z)^2+\tau\|z-\ell_p(z)d_p\|_E^2,\qquad
       \|z\|_*=\sup_p\sqrt{Q_p(z)}.
\]
As in the finite example, after replacing \(d_q\) by its negative if needed, (3) implies
\(\|d_q-\ell_p(d_q)d_p\|_E^2\le C'(1-|\ell_p(d_q)|)\)
with a universal \(C'\). Choose \(\tau C'\le1\); then \(Q_p(d_q)\le1\) for all \(p,q\), while \(Q_q(d_q)=1\). All \(Q_p\) are uniformly bounded above and below by positive multiples of \(\|z\|_E^2\): for the upper bound use the uniform boundedness of \(\ell_p,d_p\), and for the lower bound use \(z=(z-\ell_p(z)d_p)+\ell_p(z)d_p\). There is no compactness assumption on the parameter set. The quadratic midpoint identity gives
\[
 \sup_p Q_p\big((z_1+z_2)/2\big)
    \le 1-c_0\|z_1-z_2\|_E^2
     \quad\text{if }\|z_1\|_*=\|z_2\|_*=1
\]
with universal \(c_0>0\), so the norm is uniformly convex of quadratic power type. Equivalence gives completeness.

Every \(d_q\) has new norm exactly one, so all unit-source chord distances are preserved. The case \(a=0\) consists of the normalized antipodal chords and equals \(F(v)\), proving the image lies on the target sphere. Finally \(x\mapsto x^{\otimes3}\) cannot be the restriction of a real-linear map on the unit sphere of a Hilbert space of dimension at least two: compare two orthonormal vectors with their normalized sum and inspect the nonzero mixed tensor. Hence the isometric sphere embedding is nonlinear. \(\square\)
