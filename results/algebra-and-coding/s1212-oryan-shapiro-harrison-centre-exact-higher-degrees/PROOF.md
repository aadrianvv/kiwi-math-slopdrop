# Exact maximum dimensions of Harrison centres in higher degree

*Research draft. Independently checked; no external peer review.*

Let \(d\ge3\) and \(N\ge1\). A symmetric \(d\)-linear form \(F\) on an \(N\)-dimensional space \(V\) is **concise** if \(u\mapsto F(u,\cdot,\ldots,\cdot)\) is injective. Its Harrison centre is
\[
 Z(F)=\{a\in\operatorname{End}(V):F(au_1,u_2,\ldots,u_d)=F(u_1,au_2,\ldots,u_d)
       \text{ for all }u_1,\ldots,u_d\}.
\]
It is a commutative algebra. All statements below are about this symmetric multilinear algebra, or equivalently the associated divided-power forms.

For \(s>0\), take the first \(s\) ordinary degree-\(d\) monomials in small-variable-first multiset colex (compare the exponents at the largest variable on which they differ, with the smaller exponent first). Let \(b_j(s)\) be the number of degree-\(j\) divisors of this initial segment and \(\rho(s)=b_1(s)\). Put \(b_j(0)=\rho(0)=0\), and define
\[
   s_*(N,d)=\max\left\{s\ge0:1+\rho(s)+\sum_{j=0}^{d-1}b_j(s)\le N\right\}.
   \tag{1}
\]
These numbers involve just binomial coefficients: the first lower shadow of a degree-\(k\) segment of size \(\sum_{\ell}\binom{a_\ell}{\ell}\) in its \(k\)-binomial expansion has size \(\sum_\ell\binom{a_\ell-1}{\ell-1}\); iterate to obtain all the \(b_j(s)\).

**Theorem.** In characteristic zero or characteristic \(p>d\), the exact maximum of \(\dim Z(F)\) among concise symmetric \(d\)-linear forms on \(N\) variables is
\[
                       N+s_*(N,d)-\rho(s_*(N,d)).
   \tag{2}
\]
For every fixed \(d\ge3\), over **any** field the maximum is asymptotic to
\[
              \frac{((d-1)!)^{1/(d-1)}}{d}\,N^{d/(d-1)} .
   \tag{3}
\]
The lower construction for (2) also works over every field; the exact upper bound in small characteristic is not asserted here.

**Scope and priority.** The dimension problem goes back to [O'Ryan–Shapiro, *Centers of higher degree forms* (2003)](https://doi.org/10.1016/S0024-3795(03)00479-8), whose linear conjecture was disproved by Keet–Saxena cubic examples; see their later [*Centers of higher degree trace forms*](https://doi.org/10.1016/j.jpaa.2013.03.005) and [Huang–Lu–Ye–Zhang, Example 4.5](https://arxiv.org/abs/2009.12014). For **cubic tensors**, [Khoruzhii, Theorem 2](https://lemmata.iol.berlin/tensor-centroid) already gives the exact maximum in every characteristic. His [commutative orbit reduction](https://raw.githubusercontent.com/ZIB-IOL/lemmata/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/Centroid/Proof/Symmetric/Centroid.lean) and [Taylor shadow filtration](https://raw.githubusercontent.com/ZIB-IOL/lemmata/3c18a81cda4867849f7e183a3f9a52b51d082cde/lean/Lemmata/Centroid/Proof/Symmetric/Filtration.lean) are the precise cubic precedents for the reduction here. [Kassabov–Landsberg–Souza–Speegle](https://arxiv.org/abs/2608.27434) give the bound \(N^{d/(d-1)}\) without symmetry and the symmetric cubic leading constant. The new claims here concern symmetric degrees \(d\ge4\): the exact sharp colex cost and attaining family, and the sharp symmetric leading constant in all characteristics. No nonsymmetric or tensor-rank claim is made.

## 1. Algebraic orbit reduction in any degree

Work over an infinite field, which is harmless for the upper bounds by scalar extension: both conciseness and the dimension of the centre are preserved by extension, being linear rank conditions. Put \(C=Z(F)\). To check the classical centre-algebra assertion, for \(a,b\in C\) move the operators in \(F(abx,y,z,\ldots)\) to the third slot via two routes:
\[
\begin{aligned}
 F(abx,y,z,\ldots)&=F(bx,ay,z,\ldots)=F(x,ay,bz,\ldots)=F(x,y,abz,\ldots),\\
 F(abx,y,z,\ldots)&=F(bx,y,az,\ldots)=F(x,by,az,\ldots)=F(x,y,baz,\ldots).
\end{aligned}
\]
Conciseness gives \(ab=ba\), and moving both operators to the second slot proves \(ab\in C\). Thus \(C\) is a commutative unital subalgebra and acts faithfully on \(V\).

Choose \(v\in V\) of maximal orbit dimension \(m=\dim Cv\), and \(J=\{a\in C:av=0\}\). Since \(C\) is commutative, \(J\) annihilates \(Cv\). For any \(u\in V\), a regular local section \(a(t)\) of the kernel of evaluation at \(v+tu\) through \(a\in J\) exists by maximal rank and an invertible local minor. Its first coefficient gives \(au\in Cv\). Hence \(JV\subseteq Cv\), \(J^2=0\), and \(\dim C=m+\dim J\). Choose a linear hyperplane \(C'\) containing the nilradical but not \(1\), which is possible since the latter is not nilpotent. Then \(J\subseteq C'\); evaluation of \(C'\) at \(v\) has rank \(m-1\), and this is maximal for \(C'\): at any other point with orbit rank \(m\) the same square-zero argument applies, and points of smaller orbit rank already give rank at most \(m-1\).

Write \(\partial_u\) for contraction by \(u\) on divided-power forms. Identify \(a\in C\) with the symmetric form \(aF\) obtained by applying \(a\) in one slot; the map is injective by conciseness. Its fundamental identity is \(\partial_u(aF)=\partial_{au}F\). Set \(E=C'F,\ S=JF,\ s=\dim S\). The space \(S\) is supported on at most \(N-m\) variables, because \(J\) annihilates \(Cv\). For \(0\le j\le d\), denote by \(H_j\) the dimension of the degree-\(j\) part of the inverse system generated by \(S\); thus \(H_d=s\), \(H_1\le N-m\), and \(\partial_v S=0\).

## 2. Sharp shadow cost

Since contraction \(\partial_v:E\to\mathrm{DP}_{d-1}\) has maximal rank, for every \(G\in S\) and every \(u\in V\) there is a regular rational kernel section \(G(t)=\sum_{a\ge0}t^aG_a\in E[[t]]\) with \(G_0=G\) and \((\partial_v+t\partial_u)G(t)=0\). Recursion and commutation give
\[
 (\partial_v)^aG_a=(-\partial_u)^aG \quad(a\ge1).
\]
In characteristic zero or \(p>d\), polarize the pure \(a\)-fold contractions in \(u\) to obtain the whole degree-\((d-a)\) shadow of \(S\) inside \((\partial_v)^a E\). Each shadow lies in the kernel of \(\partial_v\), since \(v\) annihilates \(S\). Consecutive rank-nullity in the chain \((\partial_v)^a E\) then yields
\[
                      \sum_{j=0}^{d-1}H_j\ \le\ \dim\partial_v E=m-1.  \tag{4}
\]
In every characteristic the same first-jet argument gives at least \(H_{d-1}\le m-1\).

For any \(s>0\), Macaulay growth gives \(H_j\ge b_j(s)\) for every \(j<d\): multiset colex simultaneously minimizes all lower monomial shadows. To see the binomial rule, decompose an initial degree-\(k\) segment as all monomials in the first \(r\) variables followed by \(y_{r+1}\) times an initial degree-\((k-1)\) segment. Its immediate shadow is all degree-\((k-1)\) monomials in the first \(r\) variables, and \(y_{r+1}\) times the immediate shadow of the residual segment. (Dividing a residual monomial by \(y_{r+1}\) once either gives a monomial in the full block or one already in this latter shadow.) This is again initial; recursion gives the binomial rule above, the inverse of Macaulay growth. Iterating that necessary growth bound for the quotient annihilating \(S\) proves the stated simultaneous lower bounds. For \(s=0\) the bounds have the stated zero convention.

Combine \(H_1\le N-m\), \(m\ge1+\sum_{j<d}H_j\), and \(C\)-dimension \(m+s\). We get the feasibility condition in (1) and the upper bound \(\dim C\le N+s-\rho(s)\). The latter expression is nondecreasing in \(s\), since adding a single monomial at the end of a colex segment introduces at most one new variable (the least monomial involving the next variable uses it exactly once with the smallest old variable). This proves the upper bound (2).

## 3. Attainment and the characteristic-free leading term

Fix a nonzero feasible \(s\) and its colex segment \(\mathcal S\) in variables \(y_1,\ldots,y_{\rho(s)}\). Introduce \(z\) and the distinct degree-\((d-1)\) divided-power monomials
\[
  \mathcal Q=\{z^{[d-1-j]}M:\ 0\le j\le d-1,\ M\text{ is a degree-}j
                 \text{ divisor of some monomial of }\mathcal S\}.
\]
Use one new variable \(X_Q\) per \(Q\in\mathcal Q\), and form \(F=\sum_{Q\in\mathcal Q}X_Q^{[1]}Q\). It is concise: contracting the coefficient of \(X_{z^{[d-1]}}\) detects the \(z\)-direction, and those of \(X_{z^{[d-2]}y_i}\) then detect the \(y_i\)-directions; afterward, the \(X_Q\)-directions give the linearly independent \(Q\). The number of variables is \(N_0=1+\rho(s)+|\mathcal Q|\).

A symmetric form \(G\) has the shape \(aF\) for some \(a\in Z(F)\) if all its first contractions lie in the first contraction space of \(F\): by conciseness this defines the unique linear map \(a\), and symmetry gives the interchange identity. The first contraction space of \(F\) contains \(\mathcal Q\). Every monomial of \(\mathcal S\) and every monomial made by increasing the \(z\)-exponent of a \(Q\in\mathcal Q\) by one has all its first contractions in the span of \(\mathcal Q\). For the second set, contraction by \(z\) returns \(Q\), whereas a \(y_i\)-contraction replaces a degree-\(j\) divisor by a degree-\((j-1)\) divisor, with exactly the specified higher \(z\)-exponent. These two sets are disjoint, and the original \(F\) is independent of them since it contains the \(X_Q\) factors. Thus \(\dim C\ge1+s+|\mathcal Q|\). Add \(N-N_0\) independent one-variable pure divided powers by direct sums, each adding a centre dimension, by [O’Ryan–Shapiro, Lemma 2.2](https://doi.org/10.1016/S0024-3795(03)00479-8). This gives \(N+s-\rho(s)\); at \(s=0\), use the \(N\)-variable diagonal form. Every step uses divided-power contraction, allowing the same lower examples in all characteristics.

The characteristic-free first-shadow bound \(H_{d-1}\le m-1\) and Macaulay give \(\dim C=m+s\le N+(N-1)^{\langle d-1\rangle}\), where brackets denote Macaulay growth. For the matching leading term take all degree-\((d-1)\) monomials in \(r\) base variables as coefficients of the full Perazzo form. It uses \(r+\binom{r+d-2}{d-1}\) variables and has centre dimension at least \(1+\binom{r+d-1}{d}\); add diagonal variables up to \(N\). The largest admissible \(r\) satisfies \(r\sim((d-1)!N)^{1/(d-1)}\). The leading term of the Macaulay upper bound has the same constant, proving (3).

As a check, for \(d=3\) write \(N=r(r+3)/2+a\), \(0\le a\le r+1\), \(N\ge2\). The feasible complete old block uses all cubics on \(r-1\) variables. Allowing one more variable costs 2 for its duplicated linear shadow and support, plus one cost per new quadratic divisor; with the available \(a-2\le r-1\) such divisors, the new degree-three monomials have one occurrence of the new variable and give \(\binom{a-1}{2}\) extra cubics when this is profitable. The resulting formula is \(\binom{r+2}{3}+1+\max\{a,\binom a2\}\), exactly the known cubic formula in the overlapping characteristics.

