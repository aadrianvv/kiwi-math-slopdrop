# A local complete-intersection counterexample to Aleksandrov's differential-module assertions

Let \(k=\mathbb C\) and put
\[
 A=k[x,y]/(x^6,g),\qquad g=y^4+x^3y^2+x^5.
\]
This is a local complete intersection of length \(24\), with \(k\)-basis \(x^iy^j\) for \(0\le i<6\), \(0\le j<4\). Indeed \(g\) is monic in \(y\) over \(k[x]/(x^6)\); the only maximal ideal is \((x,y)\), and the defining pair is regular. Its socle is \(k x^5 y^3\), also seen directly by first taking the kernel of multiplication by \(x\) in the displayed basis and then taking the kernel of \(y\) there.

**Counterexample.** The element \(u=x^5y^2\) is not in the socle, since \(yu=x^5y^3\ne0\), but annihilates the whole Kähler differential module \(\Omega=\Omega^1_{A/k}\). In fact \(x^5 dx=0\) by \(d(x^6)=0\). Reducing by \(x^6=0\), \(y^4=-x^3y^2-x^5\), and \(x^5 dx=0\), the two multiples of the other differential relation are
\[
 \begin{aligned}
 x^2y\,dg &= 3x^4y^3\,dx-2x^5y^2\,dy,\\
 y^3\,dg  &= 5x^4y^3\,dx-4x^5y^2\,dy.
 \end{aligned}
\]
Their coefficient determinant is \(2\), so \(u\,dy=0\). Together with \(u\,dx=0\) this proves the claim. The socle generator \(yu\) also annihilates \(\Omega\), so \(\dim_k\operatorname{Ann}_A\Omega\ge2\).

This contradicts [Aleksandrov, *Sur certains invariants des algèbres artiniennes commutatives*, C. R. Math. 362 (2024), 751–759, Proposition 11, printed p. 756](https://www.numdam.org/item/10.5802/crmath.589.pdf#page=7), which asserts that \(\operatorname{Ann}_{A_0}(\Omega^1_{A_0/k})\) is isomorphic to \((\Delta)A_0\) with \(\Delta\) generating the socle of an Artinian Gorenstein algebra. The counterexample differs even in dimension, so it refutes either an isomorphism or an equality interpretation. It also contradicts [Corollary 12, printed p. 757](https://www.numdam.org/item/10.5802/crmath.589.pdf#page=8), that \(\Omega\) is faithful over \(A/\operatorname{Soc} A\); the proof of the article's Theorem 16 uses this faithfulness. For context, even the intermediate displayed identity \(I/I^2\cong I\otimes_k A\) near the end of the proof of Prop. 11 is printed over \(k\), whereas the standard identity tensors over \(A\otimes_k A\). The explicit counterexample does not depend on diagnosing a typo or any specific proof line.

## Length, socle, and the duality distinction

For a fully checkable module computation put \(a_j=y^j dx\), \(b_j=y^j dy\), \(0\le j<4\). As a \(k[x]\)-presentation the \(a_j\) are killed by \(x^5\), the \(b_j\) by \(x^6\), and the remaining relations are
\[
\begin{split}
 0&=4b_3+2x^3b_1+5x^4a_0+3x^2a_2,\\
 0&=3x^2a_3+5x^4a_1-2x^3b_2-4x^5b_0,\\
 0&=5x^4a_2-2x^3b_3-4x^5b_1,\\
 0&=5x^4a_3-4x^5b_2.
\end{split}
\]
These are exactly \(y^j dg=0\), since the \(y\)-basis exhausts \(A\) as a \(k[x]\)-module. Eliminate \(b_3\) using the first row. The third row becomes \(5x^4a_2-4x^5b_1=0\). The second row multiplied by \(x^2\), together with the fourth, is equivalent to \(x^4a_3=x^5b_2=0\). Adjust \(a_2'=a_2-\frac45x b_1\) and \(a_3'=a_3-\frac23x b_2+\frac53x^2 a_1-\frac43x^3 b_0\). The seven resulting generators \(a_0,a_1,a_2',a_3',b_0,b_1,b_2\) are independent cyclic summands with respective exponents \(5,5,4,2,6,6,5\) for \(x\). In this elimination the old \(x^5a_2=x^5a_3=0\) are redundant after the adjusted relations, and the eliminated \(b_3\) automatically obeys \(x^6b_3=0\). In particular \(\ell(\Omega)=33\).

The \(x\)-annihilated subspace has basis \(A_0=x^4a_0\), \(A_1=x^4a_1\), \(A_2=x^3a_2'\), \(A_3=xa_3'\), \(B_0=x^5b_0\), \(B_1=x^5b_1\), \(B_2=x^4b_2\), and multiplication by \(y\) is
\[
 \begin{array}{lll}
 A_0\mapsto A_1, & A_1\mapsto \frac45 B_1, & A_2\mapsto-\frac{2}{15}B_2,\\
 A_3\mapsto \frac53 A_2-\frac1{15}B_1, & B_0\mapsto B_1, &
 B_1,B_2\mapsto0 .
 \end{array}
\]
For example \(x^2b_3=-\frac{11}{10}B_1\) after the first row and \(x^4a_2=\frac45B_1\); substitution gives the row of \(A_3\). Thus the \(y\)-image on that seven-dimensional subspace has dimension four, and \(\operatorname{Soc}(\Omega)\) has dimension three, whereas the embedding dimension of \(A\) is two. This also contradicts the article's Assertion 14 and Proposition 15 (printed p. 757).

The derivation module really is the dual \(\operatorname{Hom}_A(\Omega,A)\), not an isomorphic copy of \(\Omega\) in general. Over the present Gorenstein algebra a Frobenius functional (e.g. extraction of the socle monomial coefficient) identifies \(\operatorname{Hom}_A(-,A)\) with \(k\)-linear duality. In particular the socle of \(\operatorname{Der}_k(A)\) is dual to \(\Omega/\mathfrak m\Omega\) and has dimension two (the two minimal differential generators). This gives a concrete nonisomorphism to \(\Omega\), contrary to the isomorphism used in the printed proof of Corollary 6 at the top of p. 756; the annihilator inclusion of that corollary itself is not refuted.

## Exact annihilator

Writing \(h=\sum_{j=0}^3 h_j(x)y^j\), substitution of
\(b_3=-5x^4a_0/4-3x^2a_2'/4-11x^3b_1/10\) into \(h b_0=0\) gives \(h_0=0,\ h_1=(11/10)x^3h_3\) modulo \(x^6\), \(x^5\mid h_2\), and \(x^2\mid h_3\). Now \(h_1 a_1=h_2 a_2=0\); substituting the displayed adjustment of \(a_3\) in \(h a_0=0\) shows that its \(b_2\) component forces \(x^4\mid h_3\), and this makes all the other components vanish. Thus \(\operatorname{Ann}_A\Omega\) is exactly the three-dimensional span of \(x^4y^3,x^5y^2,x^5y^3\).

## Scope: the length problem is not refuted

[N. Mohan Kumar's Montreal 1994 Questions 1–2, printed p. 5 of the problem list](https://arxiv.org/pdf/alg-geom/9506006#page=5) ask for a lower bound on \(\ell(\Omega)\) and its derivation-with-coefficients generalization, with equality characterizations. The present algebra has \(\ell(\Omega)=33>24-1\), so it does **not** refute either general lower bound. The paper's claimed route in the Gorenstein case cannot be used as printed because its faithfulness input is false. An independent estimate in embedding-dimension-two complete intersections illustrates the distinction: on \(A^2\) over any such nontrivial Artin complete intersection of length \(\mu\), its \(2\times2\) relation Jacobian \(J\) has determinant generating the socle, hence \(\operatorname{rank}_k((\det J)I_2)=2\). Since \(A\) is Frobenius, \(J\) and \(J^{\mathsf T}\) have equal \(k\)-ranks (using the pairing from a Frobenius functional), and \(\operatorname{adj}J\) is conjugate to \(J^{\mathsf T}\) by the fixed \(2\times2\) alternating matrix. Sylvester's rank inequality for \(\operatorname{adj}J\,J\) gives \(2\operatorname{rank}_k J-2\mu\le2\), so \(\ell(\Omega)\ge\mu-1\) there regardless of the annihilator claim. This argument uses the standard Jacobian-socle theorem already cited by Aleksandrov's Remark 7, not his Proposition 11.

A longer paper by the same author, *On certain invariants of commutative Artinian algebras*, Algebra i Analiz 36 (2024), 42–69, English translation [St. Petersburg Math. J., DOI 10.1090/spmj/1877](https://doi.org/10.1090/spmj/1877), studies the same general topic. The [Math-Net record](https://www.mathnet.ru/eng/aa1933) provides an abstract but marks its full text access restricted until November 2027. No statement about what the longer full text proves or corrects is inferred from that abstract; the exact refuted statements above are in the openly accessible C. R. Math. paper. Searches by author, title, theorem, and terms “erratum” and “counterexample” found no published correction to the C. R. Math. assertions.
