# Rank three is the sharp reflection-group threshold for spurious degrees

The ordinary [Mallows–Sloane 1973 degree-factorization condition, §2](https://doi.org/10.1017/S0305004100077161) always gives a matching homogeneous system of parameters for real or complex reflection groups in rank at most two. It already fails in rank three, even for an irreducible **real** reflection group, and even when the proposed degrees are distinct. This is a companion to the uniform high-rank families, not a new claim about the unrestricted conjecture. In particular [Galetto–Geramita–Wehlau, Remark 7](https://arxiv.org/pdf/1610.06610#page=5) already imply a rank-four reflection-group example by regrading. Targeted searches for the icosahedral example and exact degrees did not locate that example or the rank threshold. The separate universal-denominator formulation is not at issue.

## Rank at most two

In fact the sufficiency holds for any weighted polynomial ring in at most two variables over \(\mathbb R\) or \(\mathbb C\) (the same proof works over any field). The claim in rank zero is empty, and in rank one polynomiality forces the proposed degree to be a multiple of the generator weight, giving a pure power.

For \(R=K[x,y]\) with positive weights \(a,b\), suppose the formal quotient
\[
Q(t)=\frac{(1-t^d)(1-t^e)}{(1-t^a)(1-t^b)}
\]
is a polynomial with nonnegative coefficients, with \(d,e>0\). Testing at primitive \(a\)-th and \(b\)-th roots of unity (the identity is in \(\mathbb Z[t]\)) shows that each weight divides at least one of the two degree slots. If the weights can be assigned to distinct slots, take pure powers. Otherwise one slot, say \(d\), is divisible by both weights. The space \(R_e\) must be nonzero: if \(h(e)=\dim R_e=0\), the coefficient of \(t^e\) in \(Q(t)\) is \(h(e)-h(e-d)-h(0)+h(-d)=-h(e-d)-1<0\), with \(h(j)=0\) for \(j<0\). Choose a monomial \(x^i y^j\) of degree \(e\). It and \(x^{d/a}+y^{d/b}\) have only the origin as common zero even over an algebraic closure: the monomial forces one of the variables with positive exponent to vanish, and then the sum forces the other one to vanish. Hence they are a homogeneous system of parameters. This gives explicit generators without any genericity assumption. Since a reflection group's invariant ring is a weighted polynomial ring, the assertion follows in those ranks; as it is Cohen–Macaulay, its homogeneous free basis over these parameters has degree enumerator \(Q(t)\).

## The irreducible real example

Take the icosahedral reflection group \(H_3\). Its invariant ring is polynomial with generator degrees \(2,6,10\), by [Shephard–Todd, Theorem 5.1 and Table VII, No. 23, printed p.301](https://mathweb.ucsd.edu/~nwallach/shephard-todd.pdf#page=28). The same degree list holds over \(\mathbb R\) and after complexification, since group averaging commutes with extending scalars. Propose degrees \(4,8,30\). With \(z=t^2\), the formal numerator is
\[
\frac{(1-z^2)(1-z^4)(1-z^{15})}{(1-z)(1-z^3)(1-z^5)}
=1+z+z^3+2z^6+z^9+z^{11}+z^{12}.
\]
The identity follows by multiplying the polynomial on the right by the three denominator factors.

Quotient the invariant polynomial ring by the generator of degree \(2\). The quotient is a two-variable polynomial ring of weights \(6,10\). It has no homogeneous elements of degrees \(4\) or \(8\). Thus at most one of the three proposed parameters has nonzero image. If the original invariant ring were finite over their algebra, the quotient would be finite over an algebra of dimension at most one, contradicting its dimension two. The obstruction survives over either coefficient field. Together with the two-variable sufficiency, the first possible rank of failure among reflection groups is exactly three.
