# Complete generic exterior Hochster–Laksov ranks, in every generating degree

Research manuscript, 19 December 2026 UTC.

**Theorem.** Let \(V\) have dimension \(n\) over an infinite field of any characteristic, let \(d\ge2\), and take \(r\) generic forms \(F_1,\ldots,F_r\in\Lambda^dV\). Then
\[
  \operatorname{rank}\Big(V^{\oplus r}\longrightarrow\Lambda^{d+1}V,\quad
                       (v_i)_i\longmapsto\sum_i v_i\wedge F_i\Big)
       =\min\left(nr,\binom n{d+1}\right)
\]
except in exactly two cases: \((n,d,r)=(5,2,2)\), where the rank is \(9\); and \(r=1,d=n-2,n\) odd, where it is \(n-1\). This is a geometric generic statement in each characteristic (there is a nonempty Zariski-open locus). For quadrics in every \(n\ge6\) divisible by three, the maximal-rank locus also has a point over **every finite field**, at every \(r\).

This classifies the one-step exterior ranks sought in [Fröberg–Lundqvist 2018, Question 5.2](https://arxiv.org/pdf/1711.01232#page=10). In the quadratic interpretation their known exceptional case is indeed the only one. In the arbitrary equal-degree interpretation the additional parity family was already known, and was explicitly cited by the same survey in the preceding section ([Lundqvist–Nicklasson](https://arxiv.org/abs/1803.03563)). [Fröberg–Löfwall 2002, Theorems 10.1 and 10.5 and §11](https://www.maths.tcd.ie/EMIS/journals/HHA/volumes/2002/n2a10/v4n2a10.pdf#page=25) give the \(n=5\) quadratic exception, a high-relation range and computer cases. Most importantly, [Deng, arXiv:2612.04407, Corollary 9.3](https://arxiv.org/pdf/2612.04407#page=28) already proves the quadratic rank in characteristic different from two for \(3\nmid n\), and the surjective range for \(3\mid n\), over the prime field. His [open problem (5)](https://arxiv.org/pdf/2612.04407#page=34) asks for the missing injectivity when \(3\mid n\) and anticipates a counting approach. We resolve that case as well (including existence over each finite prime field), cover geometric characteristic two and the full generating-degree range, and do not claim the already-known ranges as new. This is only the first degree after the generators; it is not the full Hilbert series conjecture for exterior ideals.

## 1. Two incidence estimates

Write \(q=d+1\), \(D=\binom n q\), and \(\Phi\) for the displayed multiplication. If \(q>n\), \(r=0\), or \(q=n\), the theorem is immediate: in the last case a nonzero \((n-1)\)-form has a nonzero wedge with some vector, and the target has dimension one. In the remaining argument \(3\le q\le n-1\). One may work over an algebraic closure, because a nonzero minor polynomial over the ground field has a dense open nonvanishing locus over any infinite extension and over any infinite ground field.

For **injection** prescribe a projective nonzero tuple \([v_1,\ldots,v_r]\) with its linear span of dimension \(k\). The rank-\(k\) projective stratum has dimension \(k(n+r-k)-1\), for \(1\le k\le\min(n,r)\). As \(F_i\) vary, \(\sum v_i\wedge F_i\) describes \(\langle v_i\rangle\wedge\Lambda^{q-1}V\), of codimension \(\binom{n-k}{q}\) in \(\Lambda^q V\) by choosing an adapted basis. Thus every such stratum imposes enough conditions for generic injection if
\[
                   D-\binom{n-k}{q}\ \ge\ k(n+r-k)
                      \qquad(1\le k\le\min(n,r)).                \tag{1}
\]
The projectivization supplies strictness even when equality holds here.

For **surjection** let \([\omega]\) be a projective nonzero alternating \(q\)-form on \(V\) annihilating the image. Let \(k=\dim(V/\ker(v\mapsto\iota_v\omega))\), the dimension of its minimal support. It is at least \(q\). Choosing its support quotient and the form in that quotient gives dimension at most \(k(n-k)+\binom{k}{q}-1\). Each \(F_i\) must lie in the kernel of the map \(F\mapsto(v\mapsto\omega(v\wedge F))\) of rank \(k\) (the transpose of the contraction map); these are independent restrictions on the different \(F_i\). Hence generic surjection follows if
\[
                    r\ \ge\ n-k+\frac1k\binom{k}{q}
                         \qquad(q\le k\le n).                    \tag{2}
\]
These incidence arguments involve no division by the characteristic; all inequalities here are integer dimension comparisons written with rational scalars.

## 2. Checking the inequalities and the exceptions

For \(3\le q\le n-2,\ n\ge6\), the right side of (2) is a discretely convex function of \(k\): it is the linear function \(n-k\) plus \(\binom{k-1}{q-1}/q\). Its maximum is at an endpoint, and the endpoint at \(n\) is \(D/n\). At the other endpoint \(q\) it is \(n-q+1/q\). For \(3\le q\le n-3\) this is at most \(n-3+1/3\le(n-1)(n-2)/6\le D/n\) for \(n\ge6\). When \(q=n-2\), it is \(2+1/(n-2)\le(n-1)/2=D/n\) for \(n\ge6\). This proves surjection throughout that range at \(r\ge\lceil D/n\rceil\).

For (1) assume \(r\le\lfloor D/n\rfloor\) and write \(s=n-k\). The case \(s=0\) is automatic. For \(s\ge1\),
\[
 \frac{D-\binom{s}{q}}{n-s}-s-\frac Dn
    =s\left(\frac{\binom{n-1}{q-1}-\binom{s-1}{q-1}}
                    {q(n-s)}-1\right).                          \tag{3}
\]
If \(3\le q\le n-3,\ n\ge8\), discrete convexity bounds the chord inside the fraction below by the chord starting at \(s=1\): explicitly the fraction is at least \(D/[n(n-1)]\ge1\). Here \(\binom n q\ge\binom n3\ge n(n-1)\). For \(q=3\) the left side in (3) simplifies to \(s(n+s-9)/6\), so \(n=6,7\) are also covered since \(k\le r\le\lfloor(n-1)(n-2)/6\rfloor\) implies \(s\ge9-n\). The remaining middle-range case \(n=7,q=4\) has \(r\le5\), hence \(s\ge2\), and the chord fraction at \(s=2\) is already \(20/(4\cdot5)=1\). For \(q=n-2,\ n\ge6\), \(r\le\lfloor(n-1)/2\rfloor\). For \(k\ge3\), \(\binom{s}{q}=0\) and (3) is \(s((n-1)/(2k)-1)\ge0\). At \(k=2\) it is \((n^2-7n+8)/4\ge0\), and at \(k=1\) it is \((n-1)(n-5)/2\ge0\). This proves injection in all the stated ranges.

For \(q=n-1\) one generic \(F\in\Lambda^{n-2}V\) gives the matrix of an alternating bilinear form after identifying \(\Lambda^nV\) with the ground field and \(\Lambda^{n-1}V\) with \(V^*\). An alternating matrix has generic rank \(n\) for even \(n\), \(n-1\) for odd \(n\), by the standard alternating block decomposition (valid also in characteristic two). For two forms one can take two maximal-rank alternating matrices with distinct radical lines in odd dimension; their images sum to \(V^*\). This includes \(n=4,q=3\) and proves all \(q=n-1\) cases.

At \(n=5,q=3\), one generic \(F=e_1\wedge e_2+e_3\wedge e_4\) gives injection. Set \(U=\langle e_1,\ldots,e_4\rangle\) and \(z=e_5\), and write a second form as \(G=B+z\wedge u\) with \(B\in\Lambda^2U\), \(u\in U\). Wedge with \(F\) fills \(\Lambda^3 U\) and the line \(z\wedge F\). Modulo this five-dimensional image, the wedge products with \(G\) project to the span of \(B\) and \(u\wedge U\) in \(\Lambda^2U/\langle F\rangle\), of dimension at most four. For \(u=e_1,\ B=e_2\wedge e_3\) the dimension is four. A third form \(z\wedge e_2\) contributes the still-missing \(e_2\wedge e_4\) in that quotient, giving surjection for \(r\ge3\). This verifies all small exceptions, with no characteristic restriction.

## 3. Finite fields in the missing quadratic ranks

Take \(q=3,\ 3\mid n,\ n\ge9\), and use \(Q\ge2\) for the field size. For injection at \(r=\lfloor D/n\rfloor\), a union bound over projective rank-\(k\) tuples \((v_i)\) gives a failure probability of at most
\[
       4\sum_{k=1}^{\min(n,r)} Q^{-L_k},\qquad
       L_k=k\left(\frac13+\frac{(n-k)(2n-k-9)}6\right).           \tag{4}
\]
Indeed the number of such tuples is at most \(4 Q^{k(n+r-k)}/(Q-1)\), by choosing their image and then a linear map onto it. The factor \(4\) bounds the usual inverse product in the Gaussian binomial estimate: \(\prod_{j\ge1}(1-2^{-j})\ge147/512>1/4\). For each fixed tuple the constraint has codimension \(D-\binom{n-k}3\) as in §1. Subtracting the exponent gives \(L_k\), using \(D/n-r=1/3\). For \(n=9\), the exponents in order are \(11,17,19,18,15,11,7,4,3\), and even with \(Q=2\) the sum (including its factor \(4\)) is less than one. For \(n\ge12\), \(L_n=n/3\), and for \(k<n\), \(k(n-k)\ge n-1\), \(2n-k-9\ge n-8\ge4\) give \(L_k\ge(2n-1)/3\), hence \(L_k\ge2n/3\) by integrality. Thus (4) is at most \(4(2^{-n/3}+(n-1)2^{-2n/3})<1\). Smaller \(r\) follow by taking a subset of the chosen tuple.

For surjection at \(r=\lceil D/n\rceil\), count the projective dual alternating forms by support, again as in §1. The same factor \(4\) bounds the Gaussian binomial factor, and failure probability is at most \(4\sum_{k=3}^n Q^{-E_k}\), where
\[
                E_k=k\left(\frac23+\frac{(n-k)(n+k-9)}6\right).
\]
Here \(E_n=2n/3\) and all remaining \(E_k\ge 2+(n-1)/2\) when \(n\ge9\), because \(n+k-9\ge3\). At \(n=9\) the resulting bound is at most \(4\cdot7\cdot2^{-6}<1\), and it decreases at larger multiples of three. Larger \(r\) follow by appending forms.

For \(n=6\) a single integer fixture works over every field: writing \(ij=e_i\wedge e_j\), use the first three of
\[
    16+23+25,\qquad 14+15+25+34+56,\qquad
    13+15+34+36+46,\qquad 12
\]
for injection and all four for surjection. In the lexicographic triple basis, the 18 columns from the first three forms, restricted to rows \(3,4,12,14,10,16,7,13,19,20,17,18,9,15,11,8,6,5\) in that order, have determinant \(-1\). Appending rows \(1,2\) and columns \(21,22\) (the products of the fourth form with \(e_3,e_4\)) leaves determinant \(-1\). These determinants can be checked by the signed wedge entry rule and fraction-free elimination; the last two columns are unit vectors on the appended rows. This proves the claimed finite-field assertion and in particular Deng's open injectivity clause over every characteristic.

## 4. Ordinary Lie consequence

Let \(\mathfrak l\) be the ordinary graded Lie algebra on \(n\) degree-one generators with \(R\) generic quadratic Lie relations, and put \(s=\binom n2-R\). Its degree-three component is
\((V\otimes(\Lambda^2 V/\mathcal R))/\operatorname{im}(\Lambda^3V)\), where \(\mathcal R\) is the relation plane and the map is Jacobi on three distinct generators. Indeed antisymmetry and the Jacobi identity give precisely this degree-three presentation of the free Lie algebra before quotienting by the brackets with \(\mathcal R\). The dual map is the wedge map on \(V^*\otimes\mathcal R^\perp\). Hence
\[
             \dim\mathfrak l_3=\max\{0,ns-\binom n3\},
\]
except \(n=5,s=2\), where the value is \(1\). In particular the least \(R\) forcing the generic ordinary algebra to have class at most two is \(\lceil(n^2-1)/3\rceil\) for \(n\ge2,\ n\ne5\), and \(9\) for \(n=5\) (zero for \(n=1\)). Here “ordinary” includes the alternating bracket convention in characteristic two. This degree-three statement does not decide nilpotence in the whole range below it, and is distinct from [Fröberg–Löfwall 2026, Definition 2.7 and Theorem 3.9](https://arxiv.org/abs/2504.13591) for **Lie superalgebras generated by odd elements**.
