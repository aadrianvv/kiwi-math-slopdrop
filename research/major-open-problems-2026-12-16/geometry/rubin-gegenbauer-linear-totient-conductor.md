# A linear totient bound for rational-angle Gegenbauer zeros

For an integer parameter \(L\ge2\), if
\[
  C_n^L(\cos(\pi a/b))=0,\qquad 0<a/b<1,\quad (a,b)=1,
\]
then
\[
 \varphi(b)\le4(L-1).
 \tag{1}
\]
In particular \(b\le32(L-1)^2\) explicitly and \(b=O(L\log\log(L+3))\). This replaces the primorial-size conductor bound in the [rational-angle classification](rubin-bilyk-gegenbauer-rational-angle-zero-classification.md); the same exact finite degree test now runs over only these bounded denominators. The proof uses a sharp-enough special rational-graph argument. The general [Beukers–Smyth theorem on cyclotomic points of plane curves, §4.1](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7) is a relevant antecedent: on the graph after cancelling common factors its \(22\)-times-Newton-area bound would already give \(\varphi(b)\le22(L-1)\). Their §3.4 also uses the auxiliary Galois squaring operation. We do not claim new general torsion-point bounds.

**Rational-graph lemma.** Let \(F=P/Q\in\mathbb Q(z)\) be nonconstant, with \(F(0)\) finite and nonzero and with \(P,Q\) coprime of degrees at most \(D\). If at a primitive \(b\)-th root \(Z\) one has \(F(Z)=Z^r\) for an integer \(r\), then \(\varphi(b)\le4D\).

If \(b\) is odd, Galois squaring gives \(F(Z^2)=F(Z)^2\), with no pole at either point. Clearing denominators, the rational identity tested here is a polynomial equation in \(Z\) of degree at most \(4D\). Its polynomial is not zero: the identity \(F(z^2)=F(z)^2\) would force \(F(0)=1\), and the first nonconstant term of the Taylor expansion at zero has different order on the two sides. Thus the cyclotomic polynomial of \(Z\) has degree at most \(4D\). If \(b=2b'\) with \(b'\) odd, use \(Y=-Z\) of order \(b'\) and \(G(y)=(-1)^r F(-y)\), so \(G(Y)=Y^r\) and \(\varphi(b')=\varphi(b)\).

If \(4\mid b\), \(-Z\) is a conjugate of \(Z\) and \(F(-Z)=(-1)^rF(Z)\). Unless \(F(-z)=(-1)^r F(z)\) identically, clearing denominators gives \(\varphi(b)\le2D\). If it is an identity, \(F(0)\ne0\) forces \(r\) even. The coprime numerator and denominator are then both even: normalize \(Q(0)=1\), and uniqueness of reduced rational representation applied to \(P(-z)/Q(-z)=P(z)/Q(z)\) proves this directly. Thus \(F(z)=G(z^2)\), where \(G\) has degree at most \(D/2\) in numerator and denominator, remains nonconstant, and is finite nonzero at zero. At \(Z^2\) of order \(b/2\) it satisfies \(G(Z^2)=(Z^2)^{r/2}\). Induct on the order; \(\varphi(b)=2\varphi(b/2)\) when \(4\mid b\), proving the lemma.

For the Gegenbauer specialization put \(Z=e^{2\pi ia/b}\), \(A=A_{n,L}\) from (3) of the companion, and \(A^{\mathrm{rev}}(z)=z^{L-1}A(1/z)\). The zero equation is \(Z^{n+L}A(Z)=A^{\mathrm{rev}}(Z)\). If \(A(Z)=0\), already \(\varphi(b)\le\deg A=L-1\). Otherwise use \(F=A^{\mathrm{rev}}/A\) in the lemma. The leading and constant coefficients of \(A\) are nonzero and have unequal magnitudes; this makes \(F(0)\) finite nonzero and \(F\) nonconstant, even after common factors cancel. This proves (1).

For explicit inversion of (1), the elementary bound \(\varphi(b)\ge\sqrt{b/2}\) follows by multiplying \(\varphi(p^a)/p^{a/2}=p^{a/2-1}(p-1)\), at least one except for \(p^a=2\). The classical [Rosser–Schoenfeld totient lower bound, Theorem 15](https://doi.org/10.1215/ijm/1255631807) then gives \(b=O(L\log\log(L+3))\) by using the explicit quadratic bound inside the logarithm.
