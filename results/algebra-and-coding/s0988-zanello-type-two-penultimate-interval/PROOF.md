# Exact penultimate entries of type-two level Hilbert vectors

Let \(e\ge3\), \(r\ge2\), and set \(d=e-1\), \(N_d(k)=\binom{k+d-1}{d}\) for \(k\ge1\), \(N_d(0)=0\). Over **every field**, the possible penultimate entries \(a=h_{e-1}\) of standard graded Artinian level Hilbert vectors \((1,r,\ldots,a,2)\) of socle degree \(e\) form the interval
\[
 [a_{\min}(r,e),\min\{2r,N_d(r)\}]\cap\mathbb Z .
\]
An exact numerical formula for the lower endpoint is
\[
 a_{\min}(r,e)=\frac{r+\delta_*}{2},\qquad
 \delta_*=\min\Big\{\delta\in[0,r]\cap\mathbb Z:
       \delta\equiv r\pmod 2,\quad
       r\le 2N_d(\lfloor\delta/3\rfloor)+\delta-2\lfloor\delta/3\rfloor
          \Big\}.                                                   \tag{1}
\]
In particular, when only \(r\) is fixed, the sharp lower bound is
\[
                  a\ge\min\{r,\lceil(r+6)/2\rceil\}.
\]
It is attained at every \(r\), and for \(r\ge8\) at every \(e\ge\lfloor(r-2)/2\rfloor\) with \(e\ge3\). At fixed \(e\ge3\), (1) gives
\[
    a_{\min}(r,e)=\frac r2+\frac32\Big(\frac{(e-1)!\,r}{2}\Big)^{1/(e-1)}
                         +O_e(1).
\]
There are no such type-two algebras when \(r=1\); socle degree \(2\) simply gives \((1,r,2)\) with penultimate entry \(r\).

[Zanello, *Level Algebras of Type 2*, arXiv:math/0411228 (2004), paragraph before Theorem 3.3](https://arxiv.org/pdf/math/0411228#page=12), asks for a sharp lower bound for \(a\) at arbitrary codimension. Theorem 3.3(ii) gives \(a\ge r\) when \(r\le7\) in characteristic zero and credits Coolen's examples for \(r>7\). Theorem 3.3(i) gives the upper family via sums of powers in characteristic zero, with the evident ambient cap when the socle is fixed (e.g. \(r=2,e=3\)). Zanello's Remark 2.6 gives the antecedent two-generator construction \(F_j=\sum_i X_{j,i}Y_i^{e-1}\) with \(a=r\); our attaining construction uses all available common degree-\((e-1)\) monomials instead. The new result is the sharp lower endpoint, including its exact dependence on the socle, with characteristic-free necessity and realizations. No claim concerns simultaneous arbitrary choices of the other entries.


**Direct route from prior bounds.** The necessity of (1) can also be extracted from [Iarrobino 2004, Theorem 2.4 and Lemma 2.6](https://arxiv.org/pdf/math/0412361#page=7), together with Macaulay growth. For \(a<r\), the generic same-socle Gorenstein quotient has codimension \(q\ge r-\lceil(2r-2-a)/3\rceil=\lceil(r+a)/3\rceil\). The reverse difference of the two Hilbert vectors is an O-sequence starting \((1,a-q,\ldots,r-q,0)\), so \(r-q\le N_d(a-q)\), while \(a-q\le\lfloor(2a-r)/3\rfloor\). These inequalities give (5). Iarrobino's Remark 2.10 explicitly extends these results to positive characteristic with divided-power contraction; scalar extension handles finite fields for the necessity. Zanello's Theorem 3.3(ii) uses these ingredients only for the \(r\le7\) conclusion, not the full sharp formula or attaining families. Sections 1–2 below give a separate intrinsic pencil proof; no positive-characteristic novelty is claimed merely for the prior inequalities.

## 1. A two-output pencil associated to multiplication

Work over an algebraic closure for necessity. Put \(V=A_1\), \(U=A_{e-1}\), \(W=A_e\), so \(\dim(V,U,W)=(r,a,2)\). Write \(P:V\times U\to W\) for multiplication and \(Q:\operatorname{Sym}^dV\to U\) for the surjective product of \(d\) factors. The level condition says that any nonzero homogeneous element has a nonzero product to the top: take a maximal nonzero product, which lies in the socle. In particular \(P\) detects both \(V\) and \(U\). Thus \(V\subset U^*\otimes W\) via \(P\), and \(r\le2a\). Let \(R=V^\perp\subset U\otimes W^*\). For an output line represented by \(w\in W\setminus\{0\}\), let \(R(w)\subset U\) be evaluation of \(R\) at \(w\). A pure row \(\ell\otimes w\) belongs to \(V\) precisely if \(\ell\) annihilates \(R(w)\).

Let \(V'\) be the span in \(V\) of pure rows from general output directions, and \(C=\bigcap_{w\text{ general}}R(w)\), where intersections and spans may be taken over any sufficiently small nonempty Zariski-open set. Then \(P(V',C)=0\). We need the following more precise pencil facts:
\[
 V'=V\cap(C\otimes W^*)^\perp,\qquad
 Y:=V/V'\ \subset C^*\otimes W
 \text{ has no nonzero pure row in a general output direction}.     \tag{2}
\]
Here is the verification from [Kronecker pencil form, in the arbitrary-field notation of Iwata–Takamatsu](https://www.opt.mist.i.u-tokyo.ac.jp/~iwata/papers/KCF.pdf#page=4). Write \(R(w)\) as the column space of a pencil \(B_0+\lambda B_1\), using a basis of \(R\) as constant column coefficients. In strict-equivalence block form, regular blocks and right singular blocks have full row image generically. On their total row space (precisely \(C\)), all linear vector polynomials are in the column image pointwise generically. On a left singular block of size \((\eta+1)\times\eta\), the generic image is the orthogonal of the row \(((-\lambda)^\eta,\ldots,-\lambda,1)\). Its constant intersection is zero. Its degree-at-most-one polynomial sections have dimension \(\eta\): the defining coefficient map onto polynomials of degree at most \(\eta+1\) is surjective, by these consecutive powers and their \(\lambda\)-multiples. These sections are therefore exactly the constant linear combinations of its columns, including the zero-dimensional case \(\eta=0\). It follows blockwise that all degree-at-most-one sections of the generic images give \(R+(C\otimes W^*)\), which is precisely \((V')^\perp\). This proves the first assertion. Under the block decomposition \(V\) splits as an annihilator on \(C\) and one on the remaining rows; the latter is \(V'\). The former, identified with \(Y\), has no nonzero pure row in a general direction since \(R(w)\) on that block is all of \(C\). This proves (2). In particular all these statements work in characteristic two.

Put \(s=\dim Y\), \(b=\dim C\). By (2) and the detection by \(P\),
\[
 C^\#:=\{P(-,u):u\in C\}\subset Y^*\otimes W
\]
has dimension \(b\). Its projection to \(Y^*\) along any general one-dimensional kernel \(w\subset W\) is surjective: the dual would otherwise give a nonzero pure row of \(Y\) in direction \(w\). Consequently \(c=b-s\ge0\), \(c\le s\) (since \(b\le2s\)), and
\[
              \dim\big(C^\#\cap(Y^*\otimes w)\big)=c
                 \quad\text{for general }w .                       \tag{3}
\]

## 2. Necessity of the exact bound

If \(v\in V\) is pure in a general direction \(w\), then \(Q(v,z_2,\ldots,z_d)\in C\). In fact for a general direction \(w'\ne w\) and any pure \(x\in V\) in direction \(w'\), the symmetry of multiplication gives
\[
       P(x,Q(v,z_2,\ldots,z_d))=P(v,Q(x,z_2,\ldots,z_d))
                    \in w'\cap w=\{0\}.
\]
This exactly says \(Q(v,z_2,\ldots,z_d)\in R(w')\). Intersect and then take spans of the pure \(v\)'s. Hence \(Q\) modulo \(C\) factors through \(Y\) and yields a surjection \(\operatorname{Sym}^d Y\to U/C\). Let \(T=(U/C)^*\subset(\operatorname{Sym}^dY)^*\), \(m=\dim T=a-b\), and identify \(V'\) with its image \(D\subset T\otimes W\) under \(v\mapsto P(v,Q(-))\) on \(Y\). The map is injective by detection and surjectivity of \(Q\); equivalently it is the product row of \(v\), which kills \(C\). Write \(l=2m-\dim D\ge0\). Then
\[
       r=2m+s-l,\qquad \delta=2a-r=2b-s+l=s+2c+l.                  \tag{4}
\]

For each general output line \(w\), the subspace \(D\cap(T\otimes w)\) has dimension at least \(m-l\). For any of its forms, contracting \(d-1\) input slots gives a functional in \(C^\#\cap(Y^*\otimes w)\): indeed this contraction is \(P(-,Q(v,z_2,\ldots,z_d))\) for the corresponding \(v\in V'\), by symmetry. Its scalar degree-\(d\) form therefore depends on at most the common \(c\) variables in (3). Formally, all first-degree contractions lie in a fixed \(c\)-dimensional subspace of \(Y^*\), so the symmetric \(d\)-linear functional vanishes if one argument lies in its annihilator and factors through the corresponding quotient in every slot. This uses duals of symmetric powers, not factorial denominators. Thus
\[
                         m-l\le N_d(c).
\]
By (4), \(c\le k:=\lfloor\delta/3\rfloor\) and
\[
            r\le 2N_d(c)+\delta-2c
              \le 2N_d(k)+\delta-2k,                              \tag{5}
\]
as \(N_d(q)-q\) is nondecreasing. This proves the numerical necessity. It also shows that \(a<r\) forces \(c\ge2\), since \(N_d(c)=c\) for \(c=0,1\); then \(s\ge c\) gives \(\delta\ge6\).

## 3. Attainment at and below the diagonal

For any \(a<r\) satisfying (5), write \(\delta=3k+\rho\), \(0\le\rho\le2\). The parity of \(\delta\) is that of \(r\), so \(M=(r-k-\rho)/2\) is integral. By \(r>\delta\) and (5), \(k<M\le N_d(k)\), and \(k\ge2\). Choose \(M\) distinct divided-power monomials \(Q_i\) of degree \(d\) in \(k\) shared variables \(Y_1,\ldots,Y_k\), including all their pure powers. Take two disjoint \(M\)-variable blocks \(X_{1,i},X_{2,i}\) and \(\rho\) further variables \(Z_j\). As degree-\(e\) inverse generators use
\[
 F_1=\sum_{i=1}^{M}X_{1,i}Q_i+\sum_{j=1}^{\rho}Z_j^{[e]},\qquad
 F_2=\sum_{i=1}^{M}X_{2,i}Q_i .
\]
Multiplication by the polynomial variables on the divided-power dual is contraction (deleting one exponent). The \(X\)-contractions give the same \(M\) independent \(Q_i\) in the two generators. The \(Y\)-contractions span a \(k\)-dimensional space for each generator by the pure-power tests; these spaces occupy disjoint \(X\) blocks and are independent of every \(Q_i\). The \(Z\)-contractions are the \(\rho\) independent additional powers. Thus the penultimate entry is \(M+2k+\rho=a\); all variables contribute independently to the algebra's first degree by the very same contraction decomposition applied to a simultaneous annihilator of \(F_1,F_2\). Its dimension is \(2M+k+\rho=r\). The two generators are independent and both have degree \(e\), so the algebra is level of type two. This works over the original field, without choosing generic coefficients or dividing by any integer. For \(a=r\) take two sums of divided pure \(e\)-powers on a nontrivial partition of the \(r\) variables.

The right side of (5) is nondecreasing in \(\delta\): when \(k\) increases it changes by \(2(N_d(k+1)-N_d(k))-1\ge1\), and otherwise by one. This proves the contiguous range below \(r\) and formula (1). For \(r\ge8\), take \(k=2\), \(\rho\equiv r\pmod2\), to attain \(\lceil(r+6)/2\rceil\) whenever \(e=N_d(2)\ge\lfloor(r-2)/2\rfloor\). For \(r\le7\), \(\delta\ge6\) and parity exclude any \(a<r\). Finally \(2N_d(\lfloor\delta/3\rfloor)+\delta-2\lfloor\delta/3\rfloor=2(\delta/3)^d/d!+O_d(\delta^{d-1})\); inversion with the parity step gives the stated fixed-socle asymptotic.

## 4. The upper interval, including small fields

The ambient bounds \(a\le2r,N_d(r)\) follow from \(P\) detecting \(U\) and \(U\) being a quotient of \(\operatorname{Sym}^d V\). To realize \(r<a\le2r\) for \(r\ge3\), let \(F_1\) be the sum of the degree-\(e\) evaluation functionals at the coordinate vectors \(e_1,\ldots,e_r\). Let \(F_2\) be the sum at \(a-r\) points taken from the ordered list
\[
 e_1+e_2,\ e_1+e_3,\ldots,e_1+e_r,\ e_1+e_2+e_3 .
\]
Each block's vectors are linearly independent: the first \(r-1\) vectors of the second block are the stars, and the final one has first coordinate \(1\), different over every field from the sum \(2\) of its remaining coordinates. Thus first contractions isolate all degree-\(d\) evaluations in each block. Those evaluations are jointly independent, using first the mixed monomial on the pair \(2,3\) for the last point, then the separate mixed star monomials, and then the pure powers for the coordinate vectors. Here \(d\ge2\). The two top generators are independent by these same evaluations (or by testing mixed degree-\(e\) monomials), and \(F_1\) alone excludes linear annihilators. Hence \(a\) and \(r\) are attained. For \(r=2\), \(a=3\) is the same coordinate-block and one-star construction. The remaining \(a=4\) is allowed only if \(e\ge4\), and is attained by \(F_1=X^{[e]}+Y^{[e]}\), \(F_2=X^{[2]}Y^{[e-2]}\), whose first contractions give two pure and two distinct mixed monomials. This finishes the full interval over every field.
