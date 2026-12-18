# The product-normalized Frobenius tail bound, uniformly in both parameters

Research draft, December 18, 2026. Write \(d\ge2\) for the dimension of the Apéry lattice, so there are \(d+1\) generators. For a primitive positive integer vector \(a\), let \(g(a)\) be its Frobenius number (the largest nonnegative nongenerated integer, with \(-1\) by convention when the semigroup is all of \(\mathbb N_0\)), and write \(f(a)=g(a)+\sum_j a_j\), \(P(a)=(\prod_j a_j)^{1/d}\).

**Theorem.** For every \(d\ge2\), \(U\ge1\), and \(R>0\),
\[
 \#\{a\in\{1,\ldots,\lfloor U\rfloor\}^{d+1}:\gcd(a)=1,\ f(a)>RP(a)\}
 \ \ll_d\ U^{d+1}\min(1,R^{-d}).                                                 \tag{1}
\]
There is no coordinate comparability hypothesis. Consequently, on every bounded \(\mathcal D\subset\mathbb R^{d+1}_{\ge0}\) with nonempty interior, the upper bound \(\mathbb P(f/P>R)\ll_{\mathcal D,d} R^{-d}\) holds uniformly over \(T>0\) for which the primitive sample in \(T\mathcal D\) is nonempty. This is the precise conjectural extension of Theorem 3 in [Strömbergsson, *On the limit distribution of Frobenius numbers*, Acta Arithmetica 2012, p. 85, immediately above Corollary 1](https://www.impan.pl/shop/publication/transaction/download/product/83645#page=5). The weaker bound in that corollary loses half the exponent, up to logs, without the coordinate comparability restriction. The upper bound with his different \(s(a)\) normalization is already his Theorem 3 and is not new.

Together with [the companion lower theorem](frobenius-uniform-lower-tail.md), (1) gives the two-sided order \(R^{-d}\) for the original product \(P\) uniformly for \(1\le R\le c_{\mathcal D,d}T^{1-1/d}\). That is the natural largest polynomial scale, with a separate deterministic upper cutoff above \(C_{\mathcal D,d}T^{1-1/d}\). No uniform *relative asymptotic coefficient* is asserted.

## 1. An elementary short-vector reduction

It suffices to prove (1) for \(R\ge1\), and to sort the tuple at the cost of a fixed factor \((d+1)!\). Write \(a=(a_1,\ldots,a_d,m)\) with \(a_1\le\cdots\le a_d\le m\). For a primitive tuple the least representable element in any residue class modulo its *smallest* entry \(a_1\) has an expression of cost at most \((a_1-1)m\): in the directed residue graph a minimum-cost walk has no repeated vertex, and each step costs at most \(m\). The Frobenius number plus \(a_1\) is the maximum such least representative. Hence \(f(a)\le C_d a_1m\), and \(P(a)\ge a_1 m^{1/d}\), so the set in (1) is empty for \(R>C_d U^{1-1/d}\). We assume this cutoff below.

Now use \(m\), the largest entry, as the modulus. Let
\[
 \Lambda=\{u\in\mathbb Z^d:a_{1:d}\cdot u=0\bmod m\},\qquad
 L=P(a)^{-1}\operatorname{diag}(a_1,\ldots,a_d)\Lambda .
\]
Primitivity gives \([\mathbb Z^d:\Lambda]=m\) and
\(\Lambda^*=\mathbb Z^d+\mathbb Z\,a_{1:d}/m\): the right side is in the dual and has index \(m\) over \(\mathbb Z^d\), the order of \(a_{1:d}\) modulo \(m\). The covering radius of \(\Delta_d=\{x\in\mathbb R_{\ge0}^d:\sum_i x_i\le1\}\) for \(L\) is \(f(a)/P(a)\). This is the Kannan–Marklof covering identity; directly, in the torus of \(\operatorname{diag}(a_i)\Lambda\) the cell based over residue \(r\) has side lengths \(a_i\), and at displacement \(0\le y_i<a_i\) the gauge equals \(w_r+\sum_i y_i\), with \(w_r\) the least representable number in that residue. Indeed the nonnegativity of each shifted lattice coordinate is equivalent to nonnegativity of the integer coefficient. The supremum is \(g(a)+m+\sum_i a_i\) before scaling.

Since a fixed translated Euclidean ball of dimension-dependent radius fits inside \(\Delta_d\), the event \(f/P>R\) implies \(\operatorname{covrad}_2(L)>c_d R\). Thus \(L^*\) has a nonzero vector of length \(\ll_d R^{-1}\). This uses only a dimension-dependent constant in Euclidean transference (e.g. [Banaszczyk 1993](https://doi.org/10.1007/BF01445125)); here is an elementary proof sufficient for this purpose. Take a shortest nonzero \(u\) in the dual of any full-rank lattice \(K\). It is primitive, so the primal lies in layers with spacing \(1/\|u\|\), with transverse lattice \(K_0=K\cap u^\perp\). The dual of \(K_0\) in \(u^\perp\) is the orthogonal projection of \(K^*\), by choosing a complementary primal basis vector \(w\) with \(u\cdot w=1\) and adjusting the normal coordinate of any transverse dual functional to be integral on \(w\). For any nonzero transverse dual vector, a lift can be reduced by integer multiples of \(u\) to have normal component of length \(\le\|u\|/2\). Its total length is \(\ge\|u\|\), so the transverse shortest dual length is at least \(\sqrt3\,\|u\|/2\). Approximate a point first by its projection to a nearest layer and then by the transverse lattice in that layer. Induction on dimension, starting from an interval in dimension one, yields \(\operatorname{covrad}_2(K)\ll_d1/\|u\|\).

Writing the short dual vector via \(\Lambda^*\), there are \(t\bmod m\) and a nonzero \(b\in\mathbb Z^d\) such that
\[
 b_i\equiv t a_i\bmod m,\qquad
 |b_i|\ll_d \frac{m a_i}{P(a) R}.                                                 \tag{2}
\]
No inverse or unit requirement on \(t\) is made.

## 2. One planar lattice for all coordinate pairs

Take dyadic boxes \(M\le m<2M\), \(A_i\le a_i<2A_i\), where \(1\le A_1\le\cdots\le A_d\le M\le U\). Set
\[
 Z=(M\textstyle\prod_i A_i)^{1/d}R,\qquad K=M/Z.
\]
Then all vectors \((a_i,b_i/K)\) from (2) lie in squares of radii \(C_d A_i\), and in the **same** planar lattice
\[
 \Gamma_{m,t,K}
  =\{(x,y/K): x,y\in\mathbb Z,\ y\equiv t x\bmod m\},\qquad
 \det\Gamma_{m,t,K}=m/K\asymp Z .                                                  \tag{3}
\]
We count witness tuples, which bounds the number of original tuples, except that in the proportional case we can count original tuples directly.

Suppose first the coordinate vectors in (3) span a line. Then \(b=q\,a_{1:d}\) with \(q\ne0\) and \(|q|\ge1/h\), \(h=\gcd(a_1,\ldots,a_d)\). Indeed \(a_{1:d}/h\) is primitive in \(\mathbb Z^d\), so every integer vector on its line is an integer scalar multiple. From (2), \(h\gg_d Z/M\). For each \(h\) the number of entries in the size boxes divisible by \(h\) is at most \(\prod_i (2A_i/h)\), and summing \(h\ge\max(1,c Z/M)\) gives at most \(C_d\prod_i A_i(M/Z)^{d-1}\); this estimate is valid also when \(Z/M\) is bounded or below one. With the factor \(O(M)\) for \(m\), this equals
\[
 O_d\!\left(M^{d-1+1/d}(\textstyle\prod_i A_i)^{1/d}R^{-(d-1)}\right).
\]
Summing geometrically over the size boxes and over \(M\le U\) gives \(O_d(U^{d+1/d}R^{-(d-1)})\), at most the bound (1) in the nonempty range \(R\le C_d U^{1-1/d}\).

Now suppose the coordinate vectors span the plane. Write \(\ell=\lambda_1(\Gamma)\), \(\lambda_2=\lambda_2(\Gamma)\) for its Euclidean successive minima, and split \(\ell\) into dyadic bins \(V\le\ell<2V\). A shortest vector is primitive and thus extends to a planar lattice basis. Its parallel lattice rows have spacing \(\det\Gamma/\ell\), and points on a row have spacing \(\ell\). A complementary basis vector can be chosen of along-row component at most \(\ell/2\), by reduction modulo the shortest vector. Its length is necessarily at least \(\ell\); this gives \(\ell^2\ll Z\), and with the row spacing lower bound it also gives
\[
 \lambda_2\asymp Z/\ell.
\]
All constants in this proof depend only on \(d\) (absolute for the planar observations).

Use the fixed radius constant in (3) to classify a box as small if every vector in its square has length strictly below \(\lambda_2\), and large otherwise. Concretely take the threshold \(C'_d A_i<\lambda_2\) with the same \(C'_d\) that bounds Euclidean lengths in the square. The small boxes are an initial segment \(1,\ldots,s\). Since the coordinate vectors span the plane, \(0\le s\le d-1\), and for every bin with an actual witness we have
\[
 V\ll\sqrt Z,\quad V\ll A_1,\quad Z/V\ll A_{s+1}.                                  \tag{4}
\]
The middle inequality uses the nonzero point in the first box. The last follows from the large threshold and the comparison for \(\lambda_2\), which remains valid even if the first large box happens not to contain a selected independent point. All small-box vectors lie on the shortest line; a vector off it, together with the shortest vector, would contradict the definition of \(\lambda_2\). Counting nonzero lattice points gives \(O_d(A_i/V)\) choices there. For each large box, its side scale is at least a constant times both lattice spacings, so counting rows and then points on a row gives \(O_d(A_i^2/Z)\) choices. These upper bounds do not require a lower estimate for the count in any particular box.

## 3. Counting slope lattices in a shortest-length bin

With \(M,A_i,R,V,s\) fixed, the number of possible \((m,t)\) for plane-spanning witnesses is
\[
                         O_d(MK V^2)=O_d(M^2V^2/Z).                               \tag{5}
\]
We prove (5) by three types of shortest vector. Multiple shortest vectors can only overcount. Notice \(V\gg1\): a nonvertical vector has integer nonzero first coordinate, and a vertical vector's length is at least \(m/K\ge Z\ge1\).

* A shortest vector \((x,y/K)\) with \(xy\ne0\) has \(0<|x|\le2V\), \(0<|y|\le2KV\). For given \(m,x\), put \(h=\gcd(x,m)\). The congruence \(y=tx\bmod m\) has no solutions unless \(h\mid y\), then has exactly \(h\) solutions \(t\bmod m\). There are at most \(4KV/h\) nonzero multiples of \(h\) in this range, without a \(+1\) term because zero is excluded. Multiplying by \(h\), summing \(x\), and summing the \(O(M)\) moduli proves (5) in this case.
* If a shortest vector is horizontal, its length is exactly \(q=m/\gcd(t,m)\). For each fixed \(q\mid m\) there are \(\varphi(q)\) such \(t\), including \(q=1\) for \(t=0\). Summing moduli \(m\in[M,2M)\) and \(q\in[V,2V)\) counts at most \(C M V\): each \(q\le2M\) occurs for \(O(M/q)\) moduli, and \(\varphi(q)\le q\). By (4), \(Z/V\ll A_{s+1}\le M\), so \(MV\ll M K V^2\). This is the step where counting moduli together avoids a divisor loss.
* If a shortest vector is vertical, its length is exactly \(m/K\ge Z\), so \(V\gg Z\). The trivial \(O(M^2)\) count is at most \(O(M^2V^2/Z)\) as \(Z\ge1\). This covers all degeneracies without a genericity assumption on the planar shape.

Multiplying (5) by the two per-box estimates gives, for each bin,
\[
 \begin{aligned}
 &O_d\!\left(\frac{M^2 V^2}{Z}
    \prod_{i\le s}\frac{A_i}{V}\prod_{i>s}\frac{A_i^2}{Z}\right)\\
 &\hspace{2cm}=O_d\!\left(M R^{-d} V^{2-s} Z^{s-1}\prod_{i>s}A_i\right),
 \end{aligned}                                                                  \tag{6}
\]
using \(Z^d=M\prod_i A_i\,R^d\). The bounds count integer coordinate pairs; therefore each counted array determines its integer \(a,b\) once \(m,t,K\) and the boxes are fixed.

## 4. Summation without a coordinate-boundary logarithm

If \(s=0\), use \(V\ll\sqrt Z\) and sum \(V^2/Z\) geometrically in (6). If \(s=1\), use \(V\ll A_1\) and sum \(V\). In either case the summed bound is \(O_d(M R^{-d}\prod_i A_i)\).

For \(s=2\), the only potential logarithm in the bin sum is
\[
 Z \sum_{c Z/A_3\le V\le C A_1}1 \ll A_1 A_3 .
\]
Indeed a nonempty dyadic range entails \(Z\le C' A_1 A_3\), and \(z(1+\log(C'/z))\) is bounded when \(0<z\le C'\); take \(z=Z/(A_1A_3)\). For \(s\ge3\), (4) and geometric summation of \(V^{2-s}\) yield
\[
 \sum_V V^{2-s} Z^{s-1}
 \ll_d Z A_{s+1}^{s-2}
 \ll_d A_1 A_{s+1}^{s-1}.
\]
This also describes the \(s=2\) bound. For fixed \(A_{s+1}\) in these cases,
\[
 \sum_{\substack{A_1\le\cdots\le A_s\le A_{s+1}\\\text{dyadic}}} A_1
 \ll_s A_{s+1},
\]
because at \(A_1=A_{s+1}2^{-j}\) there are at most \((j+1)^{s-1}\) choices of the intermediate dyadic scales. The remaining sum of \(A_{s+1}^s\prod_{i>s}A_i\) is \(O_d(M^d)\) by geometric summation (the first large box has both factors, which gives total degree \(d\)). This yields \(O_d(M^{d+1}R^{-d})\) for the entire plane-spanning count in a modulus block. Sum \(M\le U\) to finish (1).

For an arbitrary bounded region with interior, the number of primitive tuples in \(T\mathcal D\) is at least \(c_{\mathcal D,d}T^{d+1}\) for large \(T\), by counting in a fixed interior rectangular box; the numerator is bounded by (1) with \(U=C_\mathcal D T\). For bounded \(T\) with nonempty sample, the deterministic cutoff and the trivial probability bound adjust the constant. This establishes all parameters in the original upper conjecture.

## 5. Consequences and exact priority

For a bounded Jordan-measurable region with nonempty interior, [Marklof's limit theorem](https://arxiv.org/abs/0902.3557) together with (1) gives moment convergence for every real \(0<p<d\), even if \(\mathcal D\) reaches the coordinate boundary. This answers the additional expectation following [Strömbergsson's Corollary 2](https://www.impan.pl/shop/publication/transaction/download/product/83645#page=6). Uniform integrability follows from (1) by integrating the tail. The companion lower and upper bounds additionally give \(\mathbb E(f/P)^d\asymp_{\mathcal D,d}\log T\) and, for fixed \(p>d\), \(\mathbb E(f/P)^p\asymp_{\mathcal D,d,p}T^{(1-1/d)(p-d)}\) by integrating the tail up to the deterministic cutoff; no leading constants in these finite-size moment divergences are asserted.

The theorem uses the classical Kannan–Marklof identity, not a new proof of the weak Frobenius limit. [Aliev–Letchford, Theorem 4.1](https://arxiv.org/pdf/1306.6031#page=9) prove a similarly named uniform \(R^{-d}\) bound for the Euclidean covering radius of the **unweighted reciprocal** cyclic lattice \(\mathbb Z^d+\mathbb Z a'/m\), normalized by \(m^{1/d}\); that random variable and cutoff are different, and their bound does not control the diagonal-scaled primal lattice in (1) near a coordinate plane. The strong published \(s\)-normalized upper bound, the product-normalized half-exponent bound, and the fixed-threshold effective results are distinct. Targeted searches for the exact product-normalized boundary-free uniform upper, including work on Frobenius limits and related covering statistics, did not locate a prior proof. The shared planar congruence lattice and horizontal averaging in (3)–(6) are the new counting mechanism.
