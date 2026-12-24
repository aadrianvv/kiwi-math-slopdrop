# Generic Jordan types of minimal quartic Gorenstein algebras between the full-Perazzo codimensions

Work over any field \(K\) of characteristic zero. Let \(A\) be a standard graded Artinian Gorenstein algebra with Hilbert vector \((1,r,h,r,1)\), where \(h\) is **the smallest possible value at the fixed codimension** \(r\). Write
\[
 r=m+\binom{m+2}{3}+t,\quad m\ge1,\quad 0\le t\le \binom{m+2}{2},\qquad C=\binom{m+1}{2}.
\]
Suppose \(t\ge8\). Put \(b=\min\{j\ge1:\binom{j+1}{2}\ge t-1\}\), \(T=\binom b2+2\) and \(k_0=C+m+b+1\). Thus \(b\ge4\) and \(T\le t\le\binom{b+1}2+1\).

For a general linear form \(e\in V=A_1\), write \(k=\mathrm{rank}(e:A_1\to A_2)\) and \(\ell=\mathrm{rank}(e^2:A_1\to A_3)\). The complete list of pairs \((k,\ell)\) on that minimum stratum is
\[
\begin{array}{c|c|c}
 t & h & (k,\ell)\\ \hline
 T   &2C+2b-1 &(k_0,\,2m+3)\\
 T+1 &2C+2b &(k_0,\,2m+2)\ \text{or}\ (k_0+1,\,2m+4)\\
 \ge T+2 &2C+2b &(k_0,\,2m+2).
\end{array}                                                            \tag{1}
\]
Every displayed pair is attained over \(K\). Moreover for a general \(e\), with \(W=\ker(e:A_1\to A_2)\),
\[
 WV=(eV)^\perp=\ker(e:A_2\to A_3)\ \subseteq eV.                       \tag{2}
\]
Here the orthogonal is for the perfect socle pairing on \(A_2\). Put \(c=h-k\), \(s=r-k\). The generic linear Jordan degree type, writing \(j_i\) for a string of length \(j\) beginning in degree \(i\), is
\[
 (5_0,\ 3_1^{\,\ell-1},\ 2_1^{\,c},\ 2_2^{\,c},\ 1_1^{\,s},\ 1_3^{\,s}).       \tag{3}
\]
Thus only the second offset in each group has two types, and the theorem applies to all but at most eight offsets per block in \(m\), a density-one set of codimensions. No assertion here about \(0\le t\le7\), non-general linear forms, positive characteristic or larger socle degree.

**Scope and priority.** The **minimum values** are an explicit rewriting of the already published [Gorenstein projection result R401, formula (1), with \(d=4,i=1,j=2\)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). They are not a new solution of Stanley's 1978 least-middle-entry question in this manuscript. The [independent quartic Hessian argument](quartic-gorenstein-minimum-alternative-hessian-proof.md) gives the same values; here its low-Hessian analysis supplies the rigidity (1)–(3) beyond the projection theorem. [Costa–Gondim, §5.2, Proposition 5.6 and its proof](https://arxiv.org/pdf/1811.02072#page=13) already recover the length and degree multiplicities from the two ranks, and give examples or classifications in other low-codimension regimes. [Macias Marques–Miró-Roig–Pérez, Theorem 3.2](https://doi.org/10.1016/j.jpaa.2025.108125) treat every linear form in *full* Perazzo algebras; [Abdallah et al., §4](https://arxiv.org/pdf/2303.16768#page=18) treat particular Perazzo threefolds. The new assertion is which ranks are possible for **arbitrary** minimizing quartic algebras throughout the intervening codimension range stated in (1), not the formula translating ranks and not a computation restricted to the witnesses.

## 1. Numerical rigidity of the two ranks

Let \(M(j)=j^{\langle2\rangle}\), the degree-two Macaulay growth. Set \(c_*=\binom m2=C-m\) and \(N'=M(c_*)=\binom{m+1}3\); then \(r=C+m+N'+t\). We use the [rank lemma and low-Hessian dichotomy, §§1–3](quartic-gorenstein-minimum-alternative-hessian-proof.md): if \(c'=\dim(WV)\), then
\[
 WV\subset eV\cap(eV)^\perp,\qquad c'\le\min(k-\ell,h-k),\qquad r\le k+M(c').
\]
If \(\ell\le2m+1\) and \(t\ge3\), that dichotomy gives \(h\ge2C+t\). Here \(h<2C+t\) for \(b\ge4\): at the first offset \(t-(2b-1)=(b-2)(b-3)/2>0\), and at all later offsets \(t-2b\ge(b-2)(b-3)/2\). Thus \(\ell\ge2m+2\), and
\[
 r\le k+M(\min\{k-(2m+2),h-k\}).                                      \tag{4}
\]
The right side increases for \(k\) up to the crossing of its two inner bounds and does not increase thereafter; for the latter assertion use \(M(j+1)\ge M(j)+1\). Values outside \(2m+2\le k\le h\) are infeasible. We use \(M(c_*+j)-M(c_*)=\binom{j+1}{2}\) for \(0\le j\le m\). All arguments below use only \(0\le b-3\le b-1\le m\).

At \(t=T\), \(h=2C+2b-1\). The central integers are \(k_0-1,k_0\); their common inner bound is \(c_*+b-2\). At \(k_0-1\), the largest possible right side of (4) has offset \(b+\binom{b-1}2=T-1\), excluding this and all smaller \(k\). At \(k_0+1\) the offset is \(b+2+\binom{b-2}2<T\), since the lost Macaulay increment is \(b-2\ge2\) and the gained \(k\) is one. This excludes every larger \(k\). At \(k=k_0\), the right side equals \(r\), so strict increase of \(M\) forces \(c'=c_*+b-2=h-k\).

At \(t\ge T+1\), \(h=2C+2b\). The central integer is \(k_0\). The right-side offsets at \(k_0-1,k_0+1,k_0+2\), respectively, are
\[
 b+\binom{b-1}2=T-1,\qquad
 b+2+\binom{b-1}2=T+1,\qquad
 b+3+\binom{b-2}2<T+1 .
\]
Thus \(k=k_0\), except that \(k=k_0+1\) is also allowed at \(t=T+1\). In the latter case the envelope is tight and \(c'=h-k\). At \(k_0\), using \(c'\le h-k_0-1\) would give \(t\le b+1+\binom{b-1}2=T\), impossible; hence here too \(c'=h-k\).

Dimension equality and \(WV\subset eV\cap(eV)^\perp\) now imply (2), and also \(\ell=k-c'=2k-h\): the radical of the form restricted to \(eV\) is its full orthogonal \(WV\). This proves the necessity in (1).

## 2. Attainment and the degree type

A pure partial Perazzo form \(\sum_i X_iG_i(u,z)\), using all degree-three monomials in \(u_1,\ldots,u_m\) together with \(t-1\) additional \(z\)-bearing monomials as in the [Hessian argument, §4](quartic-gorenstein-minimum-alternative-hessian-proof.md), attains \(h=2C+2b\) for \(t\ge T+1\). Its coefficient Jacobian has rank \(m+1\): the old pure cubes detect the \(m\) base directions, and a \(z\)-bearing coefficient gives the extra direction. Since there are precisely \(m+1\) base variables, its Hessian rank is exactly \(2m+2\) by the off-diagonal block rule. This realizes the first choice at the second offset and the unique choice later. Alternatively the form with all old coefficient cubics and precisely the \(\binom b2\) cubics \(zu_i u_j\) with \(1\le i\le j\le b-1\) has the same Hessian rank \(2m+2\), codimension \(r_m+T-1\), and middle rank \(2C+2b-2\). Add an independent one-variable quartic to realize \(t=T\); add two such quartics in disjoint variables to realize the second choice at \(T+1\). Each adds one to the codimension, the middle rank and the generic Hessian rank. All constructions have rational coefficients. Nonempty Zariski open conditions used for ranks descend to any infinite characteristic-zero field.

For (3), a general \(e\) has \(e^4\ne0\) by polarization, giving the single chain of length five; no chain of length four can start anywhere in degrees zero to four after this one uses both outer degrees. The rank \(\ell\) of \(e^2:A_1\to A_3\) now shows there are \(\ell-1\) length-three chains starting at degree one. The equal ranks \(k\) of \(e:A_1\to A_2\) and its dual in degrees two and three show there are \(k-\ell=c\) additional length-two chains at each of degrees one and two. The middle dimension is exhausted since \(\ell+2c=h\). Each of degrees one and three still has dimension \(r-k=s\) to be supplied by length-one chains. This gives the full degree type.
