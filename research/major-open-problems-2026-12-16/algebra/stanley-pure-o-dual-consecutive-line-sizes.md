# Stanley's pure-O conjecture for dual rank-three matroids with two consecutive line sizes

**Theorem.** Suppose \(N\) is a simple rank-three matroid and every line of \(N\) has size \(q\) or \(q+1\), for one integer \(q\ge2\). Then the \(h\)-vector of the independence complex of \(N^*\) is a pure O-sequence. There is no restriction on the ground-set size, the numbers of lines of either size, representability, or the coefficient field. In the genuinely nonuniform case the construction uses two different stripe heights. The result gives, for example, deletion of one arbitrary point from every Steiner line design, but does not require the design or a completion into one.

This is a nonuniform case of [Stanley, *Cohen–Macaulay complexes*, 1977, §7, p. 59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9), together with [the all-uniform-line proof](stanley-pure-o-dual-steiner-line-matroids.md). The \(q=2\) case is already covered by the [paving theorem](https://arxiv.org/abs/1008.2031), since every circuit of the dual is the complement of a rank-two flat and has size at least \(n-3\). The uniform cases are in the linked companion (when all lines have size two, both matroids are uniform). [Cook–Migliore–Nagel–Zanello, §§2–3](https://arxiv.org/pdf/1503.04335#page=3) describe this independence complex as the Alexander dual of the incidence complex of a linear space; the explicit pure O-sequence for the equipointed case in their §3.1 is instead the face vector of the **line-incidence** complex. No exact earlier mixed-line realization was found. Arbitrary nonconsecutive sizes and general corank three are not claimed.

## 1. Erosions and a mixed-height stripe

Write \(n=|N|\), \(r=n-3\), \(B_L\) for the number of \((q+1)\)-point lines, and \(B_S\) for the number of \(q\)-point lines. Put \(C_p(k)=\binom{p-k}{2}_{+}\) and \(L_p(k)=(p-1-k)_+\), so \(C_p-C_{p-1}=L_p\). The superscript plus on a binomial means zero for its upper argument below two. The desired pure O-sequence is the full ternary count less
\[
                            B_L C_q(k)+B_S C_{q-1}(k)
                          \quad\text{in degree }r-k.                    \tag{1}
\]
Indeed a subset is independent in \(N^*\) exactly when its complement contains a noncollinear triple. In the face-polynomial expression for the \(h\)-vector, remove from the uniform case all complements of size at least three lying in any rank-two flat (each such complement is on just one line). For a line of size \(\ell\), its deficit polynomial is
\( \sum_{u=3}^{\ell}\binom{\ell}{u}t^{n-u}(1-t)^{u-3}
=t^{n-\ell}\sum_{a=0}^{\ell-3}\binom{a+2}{2}t^a\).
To see the equality, factor \(t^{n-\ell}\), multiply by \((1-t)^3\), and use the binomial theorem modulo \(t^{\ell-2}\); the pre-multiplication degree is at most \(\ell-3\). This gives (1).

Identify degree-\(r\) monomials with the sites \((x,y)\ge0,\ x+y\le r\). Delete a set of top sites, and generate the order ideal by the remaining top monomials. The only possible missing lower sites are those whose entire triangle \((x,y)+\{(u,v)\ge0:u+v\le k\}\) is deleted, because these are exactly their degree-\(r\) extensions (the third exponent takes the unused degree). Thus we must give a deleted set with erosion counts (1).

Choose ordered stripe periods \(p_1,\ldots,p_M\), each \(q\) or \(q-1\), summing to \(n-1\). In a stripe of period \(p\) beginning at vertical coordinate \(y_0\), use local height \(y'=y-y_0\) in \(0,\ldots,p-2\), leaving the row \(p-1\) undeleted. Write \(D\) for the sum of all later periods, so the ambient local diagonal is \(x+y'\le R=D+p-2\). For any integer \(u\) with \(0\le pu\le D\), delete \(u\) consecutive rectangles, each of width and height \(p-1\), starting at columns \(0,p,\ldots,(u-1)p\), and the diagonal tail \(x\ge pu,\ x+y'\le R\). The rectangles fit inside the diagonal by \(pu\le D\). A full triangle cannot cross a missing column or row, already by a pure increment. For \(k\le p-2\) the rectangles contribute \(u L_p^2\); the tail's base sites at height \(y'\in[0,L_p-1]\) have \(D-pu+L_p-y'\) possible \(x\)'s. The total is
\[
                 (2u+1)C_p + [D-(p+1)u] L_p .                           \tag{2}
\]
For \(k\ge p-1\) both sides are zero.

A half-integral **total** of rectangle counts of a fixed period can be handled without a fractional set. Suppose the desired total is an integer plus \(1/2\), within the integer total capacity \(\sum\lfloor D/p\rfloor\) for that period. This will occur only when \(p\) is odd. Choose the integer floor, leaving some stripe of period \(p\) with \(D-pu\ge p\). In its tail restore the vertical slit \(x=R-\gamma,\ 0\le y'\le\gamma\), where \(\gamma=(p-3)/2\). Formerly eroded bases hitting the slit cannot come from a different component, by the gaps. A base in the tail hits it precisely when the pure horizontal increment does (the slit includes every smaller height). With \(v=x-(R-\gamma-k)\), this is exactly \(0\le v\le k,\ 0\le y'\le L_p-1,\ v+y'\le\gamma\). The left boundary of the tail cannot interfere because \(R-\gamma-k\ge pu\). Reflection of the rectangle exchanges sums at most \(\gamma\) with larger ones, as \(k+L_p-1=p-2=2\gamma+1\). This removes \(L_p(k+1)/2\) eroded bases, precisely the change from adding half a rectangle in (2), since \(C_p-(p+1)L_p/2=-L_p(k+1)/2\). Other stripes are unchanged.

## 2. Selecting the periods and rectangle counts

Assume \(q\ge3\) and \(B_L>0\); the previously known or uniform cases remove the other situations. Let \(b\in[0,q-1]\) be the residue of \(1-n\pmod q\), and define \(s\) by \(n-1=(q-1)b+qs\). If a point belongs to \(a_x\) short and \(b_x\) long lines, pair counting through it gives
\[
 a_x=b+q t_x,\qquad b_x=s-(q-1)t_x,\qquad t_x\in\mathbb Z_{\ge0}.          \tag{3}
\]
For any positive \(c\le s\) with \(c\equiv s\pmod{q-1}\), write \(c=s-(q-1)t\). Take \(c\) long periods \(p=q\) and \(a=b+q t\) short periods \(p=q-1\). These sum to \(n-1\). Place the initial \(b\) short periods first; interleave the remaining short periods in \(t\) blocks of exactly \(q\) with the long periods. If \(j\) is the number of block/long incidences in which a short block comes after a long stripe, every integer \(0\le j\le tc\) is realizable: assign each block a nondecreasing number in \([0,c]\) of preceding long stripes, with sum \(j\) (use the two neighboring quotients of \(j\) by \(t\); when \(t=0\) only \(j=0\) occurs).

Let \(D_S,D_L\) denote the sums of \(D\) over short and long stripes. We choose the **formal** totals of rectangles
\[
             U_S=D_S/q,\qquad U_L=(c+D_L-B_L)/(q-1).                   \tag{4}
\]
The short total has zero \(L_{q-1}\) coefficient in (2). It is within its total capacity: if a short stripe has \(m\) later short stripes and \(h\) later long stripes, \(D/q=((q-1)/q)m+h\le m+h\le\lfloor D/(q-1)\rfloor\). Also
\(D_S=(q-1)\binom a2+q(ac-qj)\).
Since \(q\mid n(n-1)\) by pair counting, and \(n-1\equiv-a\pmod q\), \(q\mid a(a-1)\). Hence \(U_S\) is integral or half-integral, with the half case possible only for \(q\) even, where the short period is odd.

For a long stripe with \(m\) later long stripes and \(e\) later short blocks, \(D=q[m+(q-1)e]\) exactly. Thus
\[
 D_L=q\binom c2+q(q-1)j,\qquad
 \sum_{\text{long stripes}}\lfloor D/q\rfloor=\binom c2+(q-1)j.
\]
The long total in (4) is feasible precisely when
\[
  \binom{c+1}{2}+(q-1)j
       \le B_L\le c+q\binom c2+q(q-1)j.                                \tag{5}
\]
Pair counting \((q+1)B_L+(q-1)B_S=n(n-1)/q\), reduced modulo \(q-1\), gives \(2B_L\equiv c(c+1)\pmod{q-1}\). Hence \(U_L\) is integral or half-integral, with the half case possible only for \(q\) odd, where the long period is odd. For each of the two periods any integer total up to total capacity can be distributed among the individual stripes. Use the half-slit above where needed.

With these formal totals, the sum of (2) has zero \(L_{q-1}\) coefficient; rewriting \(L_q=C_q-C_{q-1}\), its coefficient of \(C_q\) is \(c+D_L-(q-1)U_L=B_L\). The coefficient of \(C_{q-1}\) is then \(B_S\), by the same pair count: on a stripe the weighted coefficient sum (weighting \(C_p\) by \(p(p+1)\)) is \(p(p+1)+2pD\), since \(p(p+1)-(p-1)p=2p\). Summing gives \((\sum p)^2+\sum p=n(n-1)\). The actual integer rectangles and possible half-slit give exactly these formal erosion counts.

## 3. Coverage of the long-line count

It remains to show that some \(c,j\) give (5). For fixed \(c\ge2\) successive intervals (5) overlap: the lower endpoint increases by \(q-1\), while even the first interval's length is \((q-1)\binom c2\ge q-1\). Thus they cover from \(\binom{c+1}{2}\) to
\[
                         F(c)=c+q[cs-c(c+1)/2].
\]
For \(c=1\) only the gap after the very first interval \(\{1\}\) needs attention: the second lower endpoint is \(q\), and the later intervals overlap. Below we show that \(s\ne1\). Hence if \(c=1\) is a candidate, \(s\equiv1\pmod{q-1}\) implies \(s\ge q\); from (3) each point has a long line, so \(B_L\ge n/(q+1)\ge(q^2+1)/(q+1)>q-1\). Therefore this gap cannot matter.

Let \(c_0\in[1,q-1]\) be the least positive representative of \(s\bmod(q-1)\). Existence of a long line and (3) imply \(s\ge c_0\). If \(c_0<q-1\), every point has at least \(c_0\) long lines. Therefore \(B_L\ge n c_0/(q+1)\ge\binom{c_0+1}{2}\), using \(n\ge c_0q+1\). If \(c_0=q-1\), take a long line; every point on it has at least \(q-1\) long lines. Other long lines through its distinct points are distinct, giving \(B_L\ge1+(q+1)(q-2)\ge\binom q2\). These are the required lower bounds. Between consecutive candidates \(c,c+q-1\le s\),
\[
 2\left[F(c)-\binom{c+q}{2}\right]\ge
      (q-1)[c^2+(2q-3)c-q]\ge0 .
\]
The first inequality is obtained by substituting the smallest permissible \(s=c+q-1\); the second holds already at \(c=1\). The intervals therefore cover up to \(F(s)\), aside from the excluded \(c=1\) gap.

Finally \(B_L\le ns/(q+1)\) by (3), and \(F(s)=s+q\binom{s}{2}\) is at least this bound whenever \(b\le q(s-1)/2\). This is automatic for \(s\ge3\). If \(s=1\), (3) forces every point onto exactly one long line, so the long lines partition all points into \(n/(q+1)=1+(q-1)b/(q+1)<q\) groups. If there is one group the rank is two; otherwise a cross-group pair must be on a size-\(q\) line, which can take at most one point of each group. This is impossible. For \(s=2,q=3\), \(3\mid b(b-1)\) gives \(b\le1\), as needed. For \(s=2,q\ge4\), (3) forces every point onto exactly two long lines, so integrality of \(2n/(q+1)\) gives \((q+1)\mid 4b+2\). If \(b>q/2\), then \(2(q+1)<4b+2<4(q+1)\), so \(4b=3q+1\). In particular \(q\equiv1\pmod4\); multiplying \(b(b-1)\) by 16 now gives \(-3\bmod q\), contradicting \(q\mid b(b-1)\) for \(q\ge5\). This finishes the upper bound and the coverage proof.