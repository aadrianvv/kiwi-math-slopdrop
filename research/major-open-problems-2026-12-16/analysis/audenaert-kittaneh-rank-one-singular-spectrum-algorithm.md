# A two-state exact feasibility algorithm for the mixed rank-one singular spectrum

17 December 2026. Independently proof-checked companion to [the mixed rank-one singular-spectrum classification](audenaert-kittaneh-rank-one-singular-spectrum.md). Its factor theorem gives a finite, potentially exponential list of simultaneous unitary orbits. Here feasibility alone is decidable in polynomial bit time for rational input, even when the list of feasible orbits is exponentially long. No polynomial-size expanded algebraic matrix output is asserted.

## 1. Remove the forced factors and separate residue checks

Keep the main theorem's \(P,E,b,t\) (the \(t=0\) scalar case is immediate). If \(E=0\), use the separate zero-factor test from that theorem. Let \(D\) be the monic squarefree product with roots \(0\) and all distinct \(a_i\), counting zero only once, and put \(M=xP/D\). In the main theorem's weight function,
\[
 \frac{R}{xP}=\frac b x+t\sum_a\frac{w_a}{x-a},
 \qquad w_a\ge0,\quad \sum_a w_a=1 ,
\tag{1}
\]
all poles are simple. Thus \(M\) must divide \(R\). Search directly for \(S\), enforcing \(R=MS\), and test exact polynomial divisibility in
\[
 {\cal E}(x)=\frac{E(x)}{M(x)M(-x)}.
\]
A nonpolynomial quotient is a rejection. The quotient is even and nonzero, say \({\cal E}(x)=e(x^2)\). We seek \(S(x)S(-x)={\cal E}(x)\) with \(\deg S<\deg D\).

Write \(g=\deg{\cal E}/2\), the required degree of \(S\). Its leading coefficient \(L\) obeys \(L^2=(-1)^g\operatorname{lc}{\cal E}>0\). If \(g=\deg D-1\), require \(L=b+t\), since that is the sum of the residues of \(S/D\). If \(g<\deg D-1\), the residue sum is zero and one must have \(b+t=0\); in this case try both signs of \(L\). If \(g\ge\deg D\), reject.

For each nonzero pole \(a_i\), the residue \(S(a_i)/D'(a_i)\) must have the sign of \(t\) or be zero. At zero, write \(z_0=S(0)/D'(0)\). If zero is not in the \(A\)-spectrum, require \(z_0=b\) exactly; otherwise require \((z_0-b)/t\ge0\). This treats the scalar contribution \(b/x\) separately from the \(A=0\) spectral weight. Together with the already fixed residue sum, these checks are exactly (1): the inferred nonnegative weights all have sum one. At nonzero poles only the sign of \(S\) is needed. At zero its magnitude is already fixed by \(S(0)^2={\cal E}(0)\).

## 2. A parity dynamic program

A zero of \(e\) at zero of multiplicity \(m_0\) forces \(S\) to have \(m_0\) roots at zero. Each negative real root \(y<0\) of \(e\) forces the purely imaginary conjugate pair \(x=\pm i\sqrt{-y}\) in \({\cal E}\); its common multiplicity must be even, and \(S\) takes half of it at each. This is the only condition from negative real roots. Each nonreal conjugate pair of \(e\) gives a quartet of roots of \({\cal E}\). There is always a real factor choosing the pair with positive real part with its full multiplicity and omitting the reflected pair. Indeed each of these (or any valid choice) contributes only conjugate quadratic factors, positive on the real axis, so the choice affects no required sign. These selections fix all nonreal root contributions without enumerating them.

The remaining roots come from positive \(y=r^2\) of \(e\), \(r>0\), with common multiplicity \(m_r\) at \(+r,-r\) in \({\cal E}\). Choose \(k_r\in\{0,\ldots,m_r\}\) copies at \(+r\) for \(S\), and \(m_r-k_r\) at \(-r\), independently except for the pole signs. Form the list of these magnitudes and the magnitudes of the nonzero poles of \(D\) in decreasing order. Set \(m_r=0\) at magnitudes not represented among the roots. As each magnitude is processed, keep only the parity \(H\) of \(\sum_{r'>r} k_{r'}\) already chosen. Define the fixed number \(J_r=\sum_{0<r'<r}m_{r'}\) from the data. The exact sign tests are:

* At a pole \(+r\), a choice \(k_r>0\) makes \(S(+r)=0\). Otherwise its sign is \(\operatorname{sgn} L\,(-1)^H\), because only the positive roots greater than \(r\) give negative real factors.
* At a pole \(-r\), a choice \(k_r<m_r\) makes \(S(-r)=0\). Otherwise its sign is \(\operatorname{sgn} L\,(-1)^{m_0+H+k_r+J_r}\). The forced roots at zero each give one negative factor; at smaller magnitudes both signs of roots are greater than \(-r\); at larger magnitudes only positive roots are greater; and at its own magnitude the \(k_r\) positive roots are greater.
* The sign requirements at these poles are \(\operatorname{sgn}S(a)=\operatorname{sgn}(tD'(a))\) whenever \(S(a)\ne0\). Keep feasible choices and replace \(H\) by \(H+k_r\bmod 2\).

After the scan, if \(m_0>0\), \(S(0)=0\). If \(m_0=0\), \(S(0)=\operatorname{sgn} L\,(-1)^H\sqrt{{\cal E}(0)}\) (a real value is required). In either case apply the residue check at zero. Every actual feasible \(S\) passes this scan by the sign computations. Conversely an accepting path, the forced zero and imaginary roots, and the real-conjugate choice at each nonreal quartet build a real polynomial with the specified \(L\). Its product with the reflection has the same roots and leading coefficient as \({\cal E}\), hence equals it. The signs, zero residue and leading residue sum give (1) and the main theorem's reconstruction.

## 3. Exact implementation with rational data

All initial coefficient operations and divisions are over the rationals. The explicit products have degree \(O(n)\) and polynomial coefficient bit length in the input bit length; clearing denominators preserves this, and the exact quotient and gcd operations admit standard polynomial bit bounds. Squarefree decomposition and [real-root isolation for rational/integer polynomials](https://arxiv.org/abs/1011.0344) give the multiplicities and sorted real roots of \(e\). To compare positive roots of \(e\) to the rational numbers \(a_i^2\) including equality, isolate the squarefree product of \(e\) and the distinct \((y-a_i^2)\) factors and use exact evaluation/gcd to tag shared roots. Sorting squares gives the same order as sorting positive magnitudes. No complex-root approximation is needed for feasibility. Signs of \(D'(a_i)\) are rational signs, and comparisons of square roots in the leading and zero-residue checks are exact via signs followed by squaring.

The parity scan has only two states and at most \(O(\sum_r(m_r+1))=O(n)\) choices over its whole list for each leading sign. Thus the reduction gives polynomial bit-time decision for rational data. An accepting path stores integer factor choices if desired; the theorem does not require expansion of coefficients in a potentially very high-degree algebraic number field. This is a complexity refinement of the same rank-one-shift result, not a claim about the unrestricted mixed singular-spectrum question.
