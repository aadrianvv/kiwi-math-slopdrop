# Logarithmic cover numbers at every proportional exact intersection

Research draft, December 18, 2026.

A hypergraph is strictly \(t\)-intersecting if every two distinct edges intersect in exactly \(t\) vertices. For \(1\le t<r\), let \(C(r,t)\) be the largest transversal number of a finite strictly \(t\)-intersecting \(r\)-partite, \(r\)-uniform hypergraph.

**Theorem.** For every fixed \(0<a<b<1\), there are positive constants \(c_b,K_a\) such that, for every sufficiently large integer \(r\) and every integer \(ar\le t\le br\),
\[
 c_b\log r\ \le C(r,t)\ \le K_a\log r.
\]
In particular for every fixed \(\alpha\in(0,1)\) the cover number is unbounded even for \(t=\lfloor\alpha r\rfloor\), and the bound \(\tau\le r/t\) fails by a factor of logarithmic order at that exact proportion. We also give examples with \(t/r\to1\) and \(\tau\sim\log r/(2\log\log r)\), and an explicit Paley family with \(t=(r-3)/4\) and \(\tau\ge (1/2-o(1))\log_2 r\).

This answers [Bishnoi–Das–Morris–Szabó, JCTA 179 (2021), §3.1 Problem 1, printed p. 20](https://pure.tudelft.nl/ws/portalfiles/portal/86509820/1_s2.0_S0097316520301588_main.pdf#page=21), which asks for either \(\tau\le r/t\) or constructions exceeding that bound. Their Corollary 3.5 gives a constant upper bound for regular strictly intersecting hypergraphs; regularity is absent here. Theorem 3.6 bounds \(\tau\) in a range by \(r-t\), which is much larger for fixed positive proportions; we do not refute that different inequality or revisit the recent ordinary Ryser counterexamples. It is easy to refute the literal constant bound by a graph of cover number only two (change a different single coordinate of one base word for each edge, so \(t=r-2\)); the point here is the growing cover number at all proportional parameters and its correct logarithmic order. Focused primary and repository searches located no earlier logarithmic answer to the printed question. The explicit construction in §4 imports the classical Graham–Spencer domination theorem, not a new Paley character-sum estimate.

## 1. Upper bound by a degree dichotomy

Write \(m=|E(H)|\), suppose \(m>0\), let \(M\) be its edge-by-vertex incidence matrix, and put \(h=r-t\). Then
\[
 MM^{\mathsf T}=hI+tJ
\]
is invertible. For a vertex with incidence column \(u\) of degree \(d=\sum_e u_e\), the corresponding diagonal of the orthogonal projection \(M^{\mathsf T}(MM^{\mathsf T})^{-1}M\) is at most one. The inverse of \(hI+tJ\) gives
\[
 d-\frac{t d^2}{h+tm}\le h,\qquad d(1-d/m)\le h.
\]
Thus each \(d\le m/2\) is at most \(2h\), and each \(d\ge m/2\) leaves at most \(2h\) edges uncovered. If there is a vertex of the latter type, take it first. Otherwise all degrees are at most \(2h\), and counting incidences with any one edge gives
\[
 t(m-1)=\sum_{v\in e}(d(v)-1)\le r(2h-1).
\]
In either case at most \(U=1+2rh/t\) edges remain to be covered, after using at most one vertex. Take \(\ell\) independent uniform vertices of a fixed edge. Each other edge is missed with probability \((1-t/r)^\ell\), and that fixed edge is never missed when \(\ell>0\). If \(U(1-t/r)^\ell<1\), some choice covers everything remaining. In particular, for any \(1\le t<r\), even without multipartiteness,
\[
 \tau(H)\le 2+\left\lfloor \frac{\log(1+2r(r-t)/t)}{-\log(1-t/r)}\right\rfloor .
\]
For \(t/r\ge a\), this is at most \((\log r)/[-\log(1-t/r)]+O_a(1)\). The latter statement holds for all \(t/r\ge a\) (and for an empty hypergraph the result is trivial).

## 2. A random affine block family with a robust logarithmic threshold

Let \(Q=\mathbb F_q\) and \(G=\{x\mapsto ux+v:u\in Q^*,v\in Q\}\), of order \(q(q-1)\). Sample \(S\subset Q\) by including each point independently with probability \(p\in(0,1)\). There is one part for each \(g\in G\): its common vertex represents the block \(gS\), and its other vertices are separate private vertices for individual points of \(Q\setminus gS\). An edge \(e_x\) for \(x\in Q\) takes the vertex whose block contains \(x\) in each part. This translates set cover on \(Q\) into vertex cover. Tag all parts separately even when some \(gS\)'s coincide. By sharp 2-transitivity, for any \(x\ne y\) the number of \(g\) with \(x,y\in gS\) is exactly
\[
 t_0=k(k-1),\qquad k=|S|,
\]
because \((g^{-1}x,g^{-1}y)\) ranges bijectively over all ordered distinct pairs. Private vertices add no pair intersections. The rank is \(r_0=q(q-1)\). For \(0<k<q\) the edges are distinct, and every point is in some common block, so private vertices can always be replaced by common vertices in a cover.

For any ordered \(\ell\)-tuple \(g_1,\ldots,g_\ell\) of maps define \(P_x=\{g_i^{-1}x:1\le i\le\ell\}\). Each \(P_x\) has at most \(\ell\) points and each point lies in at most \(\ell\) of these sets. A greedy independent-set selection in their intersection graph picks at least \(q/(\ell^2+1)\) pairwise disjoint \(P_x\)'s. In that selection the events that \(x\) is missed by all \(g_iS\) are independent and each has probability at least \((1-p)^\ell\). Choose
\[
 \ell=\left\lfloor\frac{\log q-5\log\log q}{-\log(1-p)}\right\rfloor .
\]
For fixed \(p\), or \(p=1-1/\log q\), this is positive for large \(q\) and \(O(\log q)\). The selected independent miss count has mean at least \(q(1-p)^\ell/(\ell^2+1)\gg(\log q)^3\). Chernoff's lower-tail inequality bounds the probability that at most \(2\ell\) points are missed by \(\exp(-\Omega((\log q)^3))\), uniformly over tuples. There are at most \(|G|^\ell=\exp(O((\log q)^2))\) tuples. Thus, with probability tending to one, **every** collection of at most \(\ell\) affine blocks misses more than \(2\ell\) points. (One can pad a collection by repeated labels.) In particular it does not cover, even together with \(\ell\) arbitrary additional sets of size at most two.

Also \(k/q=p+O(q^{-1/4})\) with probability tending to one by the binomial variance bound. For any such \(S\), a uniform \(g\in G\) covers each point with probability \(k/q\). Independent choices therefore give a cover by at most \(1+\lfloor\log q/[-\log(1-k/q)]\rfloor\) affine blocks. For fixed \(p\) the original packet consequently has
\[
 \tau=\frac{\log q}{-\log(1-p)}+O_p(\log\log q),\qquad t_0/r_0=p^2+o(1)
\]
on an event of probability tending to one. With \(p=1-1/\log q\), the identical lower and upper estimates give \(\tau=(1+o(1))\log q/\log\log q\), while \(t_0/r_0\to1\). Since \(r_0=q(q-1)\), this proves the stated near-one example and leaves \(\tau\) unbounded at proximity \(1-t_0/r_0\sim4/\log r_0\).

## 3. Exact arbitrary proportional parameters

Fix \(0<a<b<1\), choose a constant \(p\) with \(b<p^2<1\), and take \(q\) a power of two with
\[
 \frac{r^{1/3}}{2\log r}<q\le \frac{r^{1/3}}{\log r}
\]
for all sufficiently large \(r\) (a non-strict lower endpoint also works). Use a realization \(S\) from §2 with the robust conclusion and size concentration. Then \(r_0,t_0\asymp_b q^2=o(r)\), \(t_0/r_0=p^2+o(1)\), and the achieved \(\ell\) is at least \(c_b\log r\) for large \(r\).

Let \(j=\lfloor t/t_0\rfloor\) and \(s=t-jt_0\). Keep the same edge index set \(Q\) and concatenate \(j\) differently tagged copies of the \(r_0\) parts above. The \(j\) copies give intersection \(jt_0\) on every pair and use
\[
 jr_0\le tr_0/t_0\le (b/p^2+o(1))r.
\]
For every nonzero \(d\in Q\), the unordered pairs \(\{x,x+d\}\) form a partition of \(Q\) because the characteristic is two. Make one part for each such partition, with each vertex representing a pair. Taken over all \(d\ne0\), the \(q-1\) parts add exactly one to each pair's intersection. Concatenate \(s\) differently tagged copies of this packet. Their total cost is \(s(q-1)<t_0q=O(q^3)=o(r)\). Fill the unused parts with separate copies of the singleton partition of \(Q\), which alter no pair counts. This constructs rank exactly \(r\) and exact intersection exactly \(t\); in particular the \(q\) edge labels are distinct.

In this combined construction all vertex blocks are either old affine images of \(S\) (possibly repeated) or have size at most two. A putative cover by at most \(\ell\) blocks misses more than \(2\ell\) points after accounting for its affine blocks, by §2, and its remaining small blocks can cover at most \(2\ell\). Thus the constructed cover number exceeds \(\ell\), proving the lower bound uniform in every indicated integer pair.

## 4. Explicit Paley option

Let \(q\equiv3\bmod4\) be prime and \(S\) the nonzero squares in \(\mathbb F_q\). In the construction of §2 use only the \(q\) translations, so \(r=q\). For \(x\ne y\), the number of common blocks covering both is the number of \(a\) for which \(x-a,y-a\in S\). With \(\chi\) the quadratic character this is
\[
 \frac14\sum_{a\ne x,y}(1+\chi(x-a))(1+\chi(y-a))=(q-3)/4.
\]
Indeed the two linear sums cancel since \(\chi(-1)=-1\), and the complete quadratic product sum is \(-1\), for instance by the bijection \(a\mapsto(x-a)/(y-a)\) from \(\mathbb F_q\setminus\{y\}\) onto \(\mathbb F_q\setminus\{1\}\). Thus \(t=(q-3)/4\) exactly.

The vertices covered by a common block \(a+S\) are the outneighbors of \(a\) in the Paley tournament with arrow \(a\to x\) when \(x-a\in S\). [Graham–Spencer, *A Constructive Solution to a Tournament Problem* (1971), theorem p. 45](https://doi.org/10.4153/CMB-1971-007-1) show that if \(q>\ell^2 2^{2\ell-2}\), every \(\ell\) vertices have a common dominator. Such a dominator is absent from the union of those \(\ell\) outneighborhoods. All singleton vertices can be replaced by common blocks, since every point is in some translated \(S\). Hence \(\tau>\ell\), giving the explicit stated logarithmic lower bound.
