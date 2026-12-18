# A negative answer to Majer’s Banach-space spectral separation question

[Pietro Majer, MathOverflow 24672, 14 May 2010](https://mathoverflow.net/questions/24672/perturbations-of-an-operator-that-disconnect-the-spectrum) asks whether, for every bounded operator \(A\) on a Banach space, some bounded \(S\) puts \(0,1\) in different connected components of \(\sigma(A+A(1-A)S)\), allowing either point to be absent. The accepted 2011 answer covers Hilbert spaces. Bill Johnson’s 15 May 2010 comment points out that on the original hereditarily indecomposable Gowers–Maurey spaces, every operator has countable spectrum, so those spaces are positive examples with \(S=0\). The distinct shift space of the same authors used below is not that original HI space. The unrestricted Banach-space assertion is false, already for a complex separable Banach space and an operator with \(\|A\|,\|1-A\|\le1\). It is a short application of an existing construction, not a new construction of an exotic Banach space.

## 1. A counterexample from Gowers–Maurey, available before the question

In [Gowers–Maurey, *Banach spaces with small spaces of operators*, arXiv:math/9407209, §4.2, pp. 14–16](https://arxiv.org/pdf/math/9407209#page=14), the complex Banach space \(X\) carries two norm-one operators \(R,L\) (right and left shift). See Lemma 11, Corollary 12 and the explicit definition just before Lemma 14. Their unital continuous algebra homomorphism
\[
\Psi:\mathcal L(X)\longrightarrow C(\mathbb T)
\]
takes \(R\) and \(L\) to the characters \(z\mapsto z\) and \(z\mapsto z^{-1}\), up to a simultaneous reversal of the Fourier convention. In particular,
\[
A=\tfrac14(2 I+R+L),\qquad
\Psi(A)(e^{i\theta})=\tfrac12(1+\cos\theta).
\]
The operator norm assertions follow by the triangle inequality for both signs of \(R+L\). The Banach space is separable because it has the indicated countable Schauder basis.

For any \(S\in\mathcal L(X)\), write \(a=\Psi(A)\) and \(s=\Psi(S)\). The set
\[
\big\{a(z)+a(z)(1-a(z))s(z):z\in\mathbb T\big\}
\]
is connected by continuity and contains both \(0\) and \(1\), since \(a(-1)=0,\ a(1)=1\). It is the spectrum of the image of \(B=A+A(1-A)S\) in \(C(\mathbb T)\), so is contained in \(\sigma_{\mathcal L(X)}(B)\): invertibility in a unital algebra is preserved by a unital homomorphism. Consequently no \(S\) works. This does not depend on whether \(\Psi\) is onto \(C(\mathbb T)\). In particular, neither the construction nor its prerequisites postdate the 2010 question.

## 2. Exact per-operator description for continuous-function Calkin algebras

There is also an essential-spectrum version that uses [Pavlos Motakis, *Separable spaces of continuous functions as Calkin algebras*, Theorem A and complex convention on p. 5](https://arxiv.org/pdf/2110.10868#page=3). Take \(X\) such that \(\mathcal L(X)/\mathcal K(X)\cong C([0,1])\), and lift the coordinate function to \(A\). For every \(S\), even the essential spectrum of \(B\) contains a connected set through \(0,1\), by the interval version of the same proof. Alternatively [Tarbard, *Operators on Banach Spaces of Bourgain–Delbaen Type*, Theorem 4.1.1](https://arxiv.org/pdf/1309.7469#page=106) gives a space with Calkin algebra the convolution \(\ell^1(\mathbb N_0)\); evaluate its absolutely convergent power series on the real interval \([0,1]\), and take \(A\) lifting the first shift.

More generally, for any complex Banach \(X\) with \(\mathcal L(X)/\mathcal K(X)\cong C(K)\) (compact Hausdorff \(K\)), write \(a\) for the image of the given \(A\). An \(S\) as in Majer’s question exists **if and only if** no component of \(K\) meets both \(a^{-1}(0)\) and \(a^{-1}(1)\). Necessity is the image of that component argument. For sufficiency, choose a clopen \(U\subset K\) containing \(a^{-1}(1)\) and disjoint from \(a^{-1}(0)\). To see this, points in distinct components in compact Hausdorff spaces are separated by a clopen set (components equal quasi-components); for a fixed point in the first closed set take a finite intersection avoiding every point of the other closed set, then a finite union covering the first set. Write \(e=1_U\). The continuous function \(s=(e-a)/(a(1-a))\) with removable values exists: on \(U\) it is \(1/a\), and on the complement it is \(-1/(1-a)\). Lift \(s\) to \(S\). Then \(B\) has image \(e\); hence \(B(1-B)\) is compact. Its spectrum is countable, and spectral mapping for the quadratic \(z(1-z)\), with finite fibers, makes \(\sigma(B)\) countable. A countable subset of the plane has singleton connected components (a nontrivial connected subset would have distance from one point ranging over a nontrivial interval). Thus \(S\) works. In particular every \(A\) on such an \(X\) works precisely for totally disconnected \(K\). For the converse of this last statement choose a continuous \(a\) distinguishing two points of any nontrivial component and taking values \(0,1\) there.

The novelty screen for the 2010 question found its Hilbert-only answer, the original sources for the operator algebras above, and no prior published connection to the spectral separation question. This note credits all substantive space constructions and asserts only the application and its exact scope.
