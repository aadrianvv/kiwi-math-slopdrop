# Integral chromatic roots with every prescribed induced-hole length

**Exact question and priority.** I. G. Dmitriev, *Слабоциклические графы с целочисленными хроматическими спектрами* (1980), Metody Diskretnogo Analiza 34, 3–7, asked whether every \(p\ge4\) occurs as the length of a chordless cycle in some graph all of whose chromatic roots are integers. The question and attribution are reproduced in [Dong–Teo–Koh–Hendy (2002), printed pp. 247–248, Problem 1](https://doi.org/10.1016/S0012-365X(01)00307-7); their displayed question starts at 5 because \(p=4\) was already known. The journal abstract gives the original \(p\ge4\) wording. [Dmitriev’s dissertation bibliography, item 56](https://www.fizmathim.com/svyazi-razlichnyh-hromaticheskih-harakteristik-grafov) confirms the Russian title and date; the original article scan was not located. Dong–Koh and Dong et al. handle lengths 4–7, and [Hernández–Luca (2005)](https://doi.org/10.1007/s00373-005-0617-0) handle additional lengths and relate the earlier *ring-of-cliques subclass* to ideal Prouhet–Tarry–Escott. Neither their stronger subclass restriction nor an assertion that the other old cases are still open is used here. Focused searches for the full Dmitriev conclusion or a general integral-root construction with prescribed holes did not locate an external prior. Qin–Zhang's December 2026 chromatic-root characterization concerns the presence of individual roots, not having only integral roots in a graph with a specified induced subgraph.

**Theorem.** For every \(p\ge4\) there is a graph with only integer chromatic roots whose set of induced cycle lengths at least four is exactly \(\{4,5,\ldots,p\}\). It can be taken chromatically equivalent to a chordal graph. More generally, for each fixed \(p\) there is one chromatic polynomial which is shared by a chordal graph and graphs having every possible longest induced-hole length \(4,5,\ldots,p\).

This is a companion application, not a second proof of the [clique-plus-path prescribed-factor theorem](chromatic-polynomial-prescribed-factor-clique-path.md).

## 1. The masks display the holes

For \(d=p-2\), apply the cited theorem with \(f(z)=z^d\), so the chromatic polynomial is
\[
                       P_G(x)=(x)_N (x-M)^d .
\]
The graph consists of a distinguished \(N\)-clique and an induced \(d\)-vertex path. The exact realization in §4 of the cited theorem uses a strictly positive number of clique vertices of every nonempty path-neighborhood mask. In particular, for each path vertex \(i\) there is a clique vertex \(c_i\) whose sole neighbor on the whole path is \(i\). We may also take \(M\le N\): the explicit construction has \(M=M_0t^2\), and any fixed path vertex sees \(M_0t^2+O_d(t)\) clique vertices, while a nonempty mask avoiding that vertex contributes a strictly positive baseline multiple of \(t^2\) to \(N\) outside its neighborhood. Here \(d\ge2\) ensures such a mask exists.

Let \(i<j\) be path indices. The consecutive path segment from \(i\) to \(j\) together with \(c_i,c_j\) is an induced cycle on \(j-i+3\) vertices. The only possible internal chords would come from the clique or from its attachments, but the two clique vertices are consecutive in this cycle and have no other neighbors on the path. Since an induced cycle of length at least four includes at most two vertices of any clique, no induced cycle is longer than \(d+2\). This proves the claimed exact set of hole lengths. The chordal equivalent is \(K_N\) plus \(d\) independent vertices each adjacent precisely to a fixed \(M\)-vertex subclique. Every added vertex is simplicial and adds exactly the factor \(x-M\).

## 2. A common polynomial across all maximum lengths

For each \(s=2,\ldots,d\), construct the same example with induced \(P_s\), clique size \(N_s\), and residual factor \((x-M_s)^s\). Take \(M_*=\max_s M_s\), and choose \(N_*\ge M_*\) with \(N_*\ge N_s+(M_*-M_s)\) for every \(s\). First add \(M_*-M_s\) universal vertices into the distinguished clique. This replaces the conditional factor for the outside path by \((x-M_*)^s\): after those universal vertices and the original clique are colored, the path's original conditional polynomial is evaluated on the color set with the new universal colors removed. For clarity, if \(a\) universal vertices have been added then the full polynomial is \((x)_a P_G(x-a)=(x)_{N_s+a}(x-M_s-a)^s\).

Next enlarge the clique to size \(N_*\) by vertices with no path neighbors. This multiplies only the falling factorial, since no new color is forbidden on the path. Neither type of new clique vertex creates or destroys an induced hole: universal vertices belong to none, and a new clique vertex with no path neighbors could have its two cycle neighbors only within the clique, giving a chord. Finally add \(d-s\) mutually nonadjacent simplicial vertices, each adjacent exactly to an \(M_*\)-vertex subclique. This again leaves all holes unaffected and now gives the common polynomial
\[
                            (x)_{N_*}(x-M_*)^d .
\]
The all-simplicial chordal construction from §1 has this polynomial as well. This does not resolve the stricter question asking that *only* length \(p\) occur, or the ideal Prouhet–Tarry–Escott problem.
