# Coprime commutators throughout finite projective special linear groups: the stable-plane mechanism

**Theorem.** For every prime power \(q\) and dimension \(n\ge4\) other than \((n,q)=(7,2)\), every element of \(\mathrm{PSL}_n(q)\) is a commutator of two elements with coprime orders. In fact every nonscalar \(g\in\mathrm{SL}_n(q)\) is such a commutator before quotienting, and the first factor can be chosen to have one fixed prime order \(\ell\) with \(\operatorname{ord}_{\ell}(q)=n-1\), depending only on \(n,q\). The second factor has a rational invariant plane. The separate rank-two proof covers \(\mathrm{PSL}_3(q)\) for \(q\ge5\); the [companion completing the family](shumyatsky-complete-type-a-small-residue.md) gives the remaining cases. The family \(\mathrm{PSL}_2(q)\) is already [Pellegrini–Shumyatsky](https://arxiv.org/abs/1209.6377). The single rank-six binary exception here is an exception of the primitive-divisor method, not a proposed counterexample.

This is a full untwisted type-A large-rank answer to [Shumyatsky's coprime commutator conjecture, Kourovka 18.117](https://alglog.org/20tkt.pdf#page=136), with arbitrary center and no restrictions on the target's rational canonical form. The main new observation is a two-dimensional invariant-subspace normalization of a conjugator coset. It uses an existing exact cyclic class product theorem, not a new proof of any Thompson-type product result. Older scopes and bounded computational checks are in [Lucchini–Spiga](https://arxiv.org/abs/2504.02330) and [Ferudun](https://eulersolve.org/papers/kou-18-117/). Focused searches did not locate this unbounded all-center type-A consequence. The separate centerless proof via the degree-\(n\) torus and the opposite-regular-unipotent approach are not needed here.

## 1. A fixed prime-order source class covers all nonscalar targets as differences

Work over \(K=\mathbb F_q\), and put \(E=\mathbb F_{q^{n-1}}\). By [Zsigmondy](https://doi.org/10.1007/BF01692444), \(q^{n-1}-1\) has a primitive prime divisor \(\ell\), because the exponent \(n-1\ge3\) excludes the exponent-two exceptions and \((q,n-1)\ne(2,6)\). Choose \(\xi\in E^\times\) of order \(\ell\). It has minimal polynomial of degree \(n-1\) by the multiplicative order of \(q\bmod\ell\). Its norm to \(K\) is 1 since \(\ell\mid(q^{n-1}-1)/(q-1)\). On \(V=L\oplus E\), where \(L\) is a line over \(K\), take
\[
 A=1_L\oplus m_\xi \in\mathrm{SL}_n(q).
\]
Its order is \(\ell\). Its two block minimal polynomials are coprime (the linear polynomial \(X-1\), and an irreducible of degree \(n-1\)); their product is the characteristic polynomial. Thus \(A\) and \(A^{-1}\) are cyclic and decomposable in dimensions \(1,n-1\).

We invoke [Bünger–Nielsen, *A matrix-decomposition theorem for \(\mathrm{GL}_n(K)\)*, Linear Algebra Appl. 298 (1999), 39–50, Theorem 1.2](https://doi.org/10.1016/S0024-3795(99)00138-X), with its scope explicitly restated and reproved in [Nielsen, arXiv:2606.17885v2, Theorem 1.2](https://arxiv.org/pdf/2606.17885#page=1): the product of two cyclic general linear classes, one of them decomposable into dimensions \(1,n-1\), contains every nonscalar matrix of the product determinant. In particular, in the two classes \(A^{\mathrm{GL}_n(K)}\) and \((A^{-1})^{\mathrm{GL}_n(K)}\), both factors have determinant one, and every nonscalar \(g\in\mathrm{SL}_n(q)\) is \(A_1 A_2^{-1}\) for conjugates \(A_1,A_2\) of \(A\). This uses the general linear classes, with no assertion that they were joined by a determinant-one conjugator at this step.

## 2. The invariant-plane correction of a general linear conjugator

Take any \(y\in\mathrm{GL}_n(K)\) satisfying \(y A_1 y^{-1}=A_2\). Choose the decomposition \(L\oplus E\) for \(A_1\) by transporting the one above under a general linear change of basis. The matrices \(C(b,a)=b\,1_L\oplus m_a\), with \(b\in K^\times\) and \(a\in E^\times\), centralize \(A_1\); hence \(Y=y C(b,a)\) effects exactly the same conjugation. We choose \(a\) to make \(Y\) stabilize a rational two-plane independently of \(b\), and then choose \(b=(\det y\cdot N_{E/K}(a))^{-1}\) to get \(\det Y=1\).

If \(yL\ne L\), use \(W=L+yL\), which has dimension two. The projection \(\pi_E(W)\) along \(L\) is a line \(P\), and \(R=y^{-1}(W)\cap E\) is a line too: \(y^{-1}(W)\) contains \(L\) and has dimension two. Choose nonzero \(p\in P,r\in R\), and \(a=r/p\in E^\times\). Then \(C(b,a)(W)\subset L+R=y^{-1}(W)\) for every \(b\), so \(Y W=W\).

If \(yL=L\), identify the quotient \(V/L\) with \(E\) and let \(\bar y\) be the induced invertible \(K\)-linear map. For any \(p\in E^\times\) choose \(a=\bar y^{-1}(p)/p\). Then \(Y\) induces a map fixing \(p\) on the quotient, independently of \(b\), so \(W=L+Kp\) is invariant.

A matrix with an invariant two-plane has characteristic polynomial factored into degrees \(2\) and \(n-2\). Its eigenvalues therefore all have degrees at most \(n-2<n-1\), since \(n\ge4\). If \(\ell\) divided \(|Y|\), its semisimple part would have an eigenvalue of multiplicative order divisible by \(\ell\) (the unipotent part has characteristic-power order). That eigenvalue would have degree divisible by \(n-1=\operatorname{ord}_{\ell}(q)\), which is impossible. Hence \(\ell\nmid |Y|\) and
\[
 g=A_1 Y A_1^{-1}Y^{-1}=[A_1,Y]
\]
is the desired coprime commutator in \(\mathrm{SL}_n(K)\). In the projective quotient the factor orders divide the original orders and remain coprime; scalar targets project to the identity.