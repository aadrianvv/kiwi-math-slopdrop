# Ordinary local complete intersections with a reduced line-pair tangent conic

Research manuscript, 19 December 2026 UTC. This is the split-conic companion to the [uniform-tangent census](iarrobino-local-complete-intersection-ordinary-tangent-hilbert-profiles.md), toward the [Iarrobino local complete-intersection question](https://doi.org/10.1090/MEMO/0514) (precise later attribution and distinct \(h_2=3\) prior in [Jelisiejew–Masuti–Rossi, introduction and Theorem 1](https://arxiv.org/pdf/2202.04021#page=2)). The two notes together cover every **reduced** tangent conic with a transverse second tangent form. No claim concerns a doubled line, a point where the tangent forms are not transverse, or arbitrary local complete intersections. The numerical symmetric-decomposition formula in the other companion retains its uniform-flag hypothesis.

**Theorem.** Over an infinite field with all directions split (or geometrically over its algebraic closure), let \(f,g\in K[[x,y,z]]\) have respective orders \(2,d\), \(d\ge2\), with \(f^*\) a pair of distinct lines and \(g^*\) cutting \(d\) distinct points on each line, away from their crossing. Let \(B=K[[x,y,z]]/(f,g)\). Choose the parameter \(t\) nonzero on all tangent directions and on the crossing of the two projective lines. By a change of coordinates fixing \(t\), and multiplication by a unit, write
\[
                            f=xy-t^m,\qquad 3\le m\le\infty,
\]
where \(m=\infty\) means \(xy=0\). The exact Hilbert vectors of Artinian sections \(B/(h)\), including on any fixed such filtered lift \(B\), are given by the branch-order tests (1)–(2) below and the following explicit subset costs. If a selected subset has \(r\) branches on one tangent line and \(s\) on the other, put
\[
 \tau_{r,s}(m)=
 \min_{0\le b<r+s}\left\{
   \binom{r+s-b}{2}+\binom{b+1}{2}+(m-2)\binom{b-s+1}{2}\right\},
 \qquad 3\le m<\infty,                                                            \tag{*}
\]
and
\[
                      \tau_{r,s}(\infty)=\binom r2+\binom s2+\min(r,s).
\]
Here \(\tau_{0,0}=0\) in all cases and \(\binom{x}{2}=x(x-1)/2\) is the polynomial even for negative integer \(x\), not the positive-part convention. Thus the original complete-intersection sections are classified by the two sorted lists of branch orders and the single formal surface exponent \(m\); the higher jets of the branches need not be specified. Within this stratum the case \(m\ge d\) has exactly the same costs as \(\infty\). Any lower bound on the quotient order of \(h\) simply restricts the smallest branch order.

## 1. Subcurve colengths determine mixed cuts on every split ordinary curve

This step also applies to the split ordinary curves of arbitrary embedding dimension in the first note, without uniformity. Use the normalization embedding \(B\subset T=\bigoplus_s K[[t]]\) and its strict \(\mathfrak m_B\)-adic filtration. The image \(B\) is a \(K[[t]]\)-lattice with a full tail \(t^{j_0}T\subset B\). For any subset \(J\) of branches let
\[
          \tau_J=\operatorname{length}_{K[[t]]}\bigl(K[[t]]^{J}/\pi_J B\bigr),
          \qquad \tau_\varnothing=0 .
\]
This is the normalization colength of that reduced subcurve. If \(c=(c_s)\) is a nonnegative integer list, write \(V(c)=B\cap\bigoplus t^{c_s}K[[t]]\). Then
\[
                      \Phi(c):=\dim_K B/V(c)
                             =\max_J\left(\sum_{s\in J}c_s-\tau_J\right).          \tag{1}
\]
Indeed, set \(T(c)=\bigoplus t^{c_s}K[[t]]\). The codimension is \(\operatorname{length}(T/T(c))-\operatorname{length}(T/(B+T(c)))\). Over the discrete valuation ring \(K[[t]]\), the latter length is the minimum order of a full-size minor from the matrix of \(B\)-generators and the columns \(t^{c_s}e_s\), by Smith normal form. Expansion along any chosen diagonal columns leaves a minor of the \(B\)-matrix on the complementary row set \(J\), whose minimum order is exactly \(\tau_J\) by the same calculation in \(K[[t]]^J\). This proves (1).

A labelled list \(\nu=(\nu_s)\) of positive integers is the list of exact branch orders of some \(h\in B\) if and only if \(\Phi(\nu+e_s)>\Phi(\nu)\) for every \(s\): each stricter cut then excludes a proper subspace of \(V(\nu)\), and a finite union of proper vector subspaces over an infinite field cannot cover it. Equivalently, every branch belongs to some maximizing subset in (1) at \(c=\nu\), since increasing one coordinate by one changes each integer objective by zero or one. Set \(c_s(q)=(q-\nu_s)_+\). The resulting Hilbert function is
\[
          H_{B/(h)}(q)=r_q-\Phi(c(q+1))+\Phi(c(q)),\qquad q\ge0.                    \tag{2}
\]
Here \(r_q=\dim \mathfrak m_B^q/\mathfrak m_B^{q+1}\) is the graded tangent-cone rank. As in the first note, strictness and the nonzerodivisor \(h\) give \((h)\cap\mathfrak m_B^q=hV(c(q))\), hence (2). In the line-pair case \(r_q=\min(2q+1,2d)\), and (1) can be maximized by taking the top \(r\) and \(s\) values of \(c_i\) in the two groups for each cardinality pair. Multi-index valuation cuts themselves are classical; see [Campillo–Delgado–Gusein-Zade](https://arxiv.org/abs/1303.3648). The use here is to compute the ordinary section profiles from the whole set of subset colengths.

## 2. Formal line-pair model and its exact subset minors

Choose linear \(x,y\) giving \(f^*=xy\). Since \(t\) is nonzero at the crossing \([x=y=0]\), \(x,y,t\) are independent. In each total degree \(k\ge3\), write the terms involving \(x\) or \(y\) as \(xA+yD\) with \(A,D\) homogeneous of degree \(k-1\). Shifting \(y,x\) respectively by the corresponding negatives eliminates these terms to order \(k\) using \(xy\); the products of corrections have higher degree, earlier pure \(t\) terms stay unchanged, and the successive coordinate changes converge formally. This leaves \(xy+\phi(t)\), which becomes \(xy-t^m\) after scaling one coordinate and multiplying the equation by a unit. The argument does not divide by two. All changes below the normalization of a nonzero constant unit are tangent to the identity, so preserve the transverse ordinary tangent data.

For finite \(m\), on branches tangent to \(y=0\) we have \(x_s=t\alpha_s(t)\), and on branches tangent to \(x=0\), \(y_s=t\beta_s(t)\) and \(x_s=t^{m-1}/\beta_s(t)\). In each group the displayed unit leading coefficients are nonzero and distinct: the directions are distinct and normalized by \(t=1\), and none is the crossing. Thus the \(x_s\) valuations on the two groups are \(1,m-1\), and the corresponding normalized units of \(x_s\) also have distinct leading values within each group.

As \(K[[t]]\)-module the projected ring is generated by the evaluations of \(1,x^\ell,y^\ell\) for positive \(\ell\), since \(xy=t^m\). All formal sums give elements of this module: the monomial-generated submodule of the finite free normalization module is finitely generated over \(K[[t]]\), hence closed, and truncations converge in the \(t\)-adic topology. Equivalently use Laurent exponent columns
\[
                              t^{m(-\ell)_+} x_s^\ell,\qquad \ell\in\mathbb Z .
\]
A nonzero full-rank \(k\times k\) selected-column minor has distinct ordered exponents \(\ell_1<\cdots<\ell_k\), \(k=r+s\). Its order is at least
\[
                   m\sum_{j=1}^k(-\ell_j)_+
                    +(m-1)\sum_{j=1}^s\ell_j
                    +\sum_{j=s+1}^k\ell_j.                                    \tag{5}
\]
The bound comes from assigning the smallest \(s\) exponents to the high-valuation group, the only assignment of an exponent subset achieving the minimum when both groups are used; any swap across groups increases order. Each indexed exponent contributes a piecewise-linear cost decreasing strictly toward zero on the negative side and increasing strictly from zero on the positive side. If there is a gap and its left endpoint is negative, shift the prefix one toward zero; if the left endpoint is nonnegative, shift the suffix one toward zero. Either reduces the cost without changing group index or collapsing distinct exponents. A minimizing consecutive interval contains zero by the same shift idea.

Take the minimizing consecutive exponents \(-b,\ldots,k-1-b\). Within each group the initial minimal-order block is a monomial-power times an ordinary Vandermonde in the nonzero distinct unit leading values; this is nonzero even for negative exponents. The minimal-order term of the full determinant is, up to sign, the product of those two block determinants. Thus (5) is sharp. For consecutive exponents it equals
\[
       \binom{k-b}{2}+(m-1)\binom{b+1}{2}
                    +(m-2)\bigl(\binom{s}{2}-sb\bigr),
\]
which is exactly \((*)\). Smith normal form therefore gives the stated \(\tau_{r,s}\), for all filtered lifts with this normal form.

For \(m=\infty\), positive powers of \(x\) and \(y\) separately have support on the two respective groups. A minor without the common constant column needs \(r,s\) such columns with cost at least \(\binom{r+1}{2}+\binom{s+1}{2}\). A minor with the common column uses either \(r-1\) powers of \(x\), \(s\) of \(y\), or \(r\) and \(s-1\); the two costs are \(\binom r2+\binom{s+1}{2}\) and \(\binom{r+1}{2}+\binom s2\) where applicable. These are attained with consecutive powers by Vandermonde in each group (positive powers without a constant require the units to be nonzero). This proves the asserted minimum, including a group of size zero. Finally the forward difference of the expression in \((*)\) as \(b\) increases by one is \(m(b+1)-[r+(m-1)s]\). When \(m\ge|r-s|\), the minimum is attained at one of the eligible \(b=s-1,s\), giving exactly the \(\infty\) cost. In particular this holds on every subset for \(m\ge d\).

As an explicit difference already at \(d=4\), take \(g=\prod_{a=1}^4(x+y-a t)\) and compare \(m=3\) with \(m=\infty\) over characteristic zero. Prescribe branch order four on the four \(y=0\) directions and order eight on the other four. Both lists are realized by the conductor, with identical labels. On the first group the cuts to two jets have ranks three in both cases; to three jets they have ranks seven and six, respectively. Indeed degree one contributes two beyond the constant, two-variable quadratic evaluations contribute three, and \(y/t^2\) at \(m=3\) contributes the reciprocal of the \(x/t\) leading values, independent of evaluations of \(1,x/t,(x/t)^2\) at four distinct nonzero values. At \(m=\infty\) that contribution is zero. Therefore (2) gives \(H_{B/(h)}(6)=4\) and \(5\), respectively. The same labelled branch orders do not determine the profile from the tangent cone alone; \((*)\) specifies the filtered datum governing this distinction.
