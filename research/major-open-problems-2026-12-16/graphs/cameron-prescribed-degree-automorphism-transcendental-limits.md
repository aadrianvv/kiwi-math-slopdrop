# Beyond regular graphs: Cameron's conditional automorphism limit can be transcendental

[Cameron, BCC17.13 / DM355, 1999](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=44) asks whether the rational conditional automorphism-group limits for dense random labeled graphs have analogues in other random graph models, in particular fixed-degree regular graphs. The fixed-degree part and its exact powers and weights are already covered by the [regular-graph proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/graphs/cameron-random-regular-automorphism-group-rational-limits.md). Here the model is uniform simple labeled graphs with a prescribed, possibly nonconstant, bounded degree sequence. The same finite mechanism yields a limit for convergent positive degree proportions, but this limit need not be rational or even algebraic. If the proportions are allowed to oscillate, the limit need not exist. The counterexamples use only degrees 3 and 4 and the fixed Klein four group \(V_4\).

## 1. The general prescribed-degree limit and its finite formula

Fix a nonempty finite set \(D\subset\{3,4,\ldots\}\). Give each labeled vertex a prescribed degree in \(D\), with total even, and suppose the frequency \(n_j/n\) of each \(j\in D\) tends to \(\pi_j>0\). Write \(\overline d=\sum_{j\in D}j\pi_j\). Choose \(G_n\) uniformly from the simple graphs with these labeled degrees. For every finite abstract group \(\Gamma\) the two probabilities \(\Pr(\Gamma\hookrightarrow\operatorname{Aut}G_n)\) and \(\Pr(\operatorname{Aut}G_n\cong\Gamma)\) have equivalents \(Cn^{-a}\), where \(a\) is a nonnegative integer independent of the positive proportions on \(D\) and \(C>0\) is a computable rational function of the proportions. In particular the conditional limit exists.

**Uniform support tail with nonconstant degrees.** Let \(\delta=\min D\), \(D_*=\max D\) and \(N\) be the number of stubs. Use the configuration model and divide upper bounds by its simplicity probability, bounded below for all sufficiently large \(n\) (in the bounded-degree case of [Janson, Theorem 1.4 and Corollary 1.5](https://arxiv.org/pdf/math/0609802)). In a simple configuration, a vertex automorphism \(\sigma\) uniquely lifts to a bundle-preserving permutation of the stubs commuting with their pairing: the stub at \(v\) directed toward \(w\) maps to the stub at \(\sigma v\) directed toward \(\sigma w\). Suppose \(\sigma\) moves \(s\) vertices in \(r\) cycles of lengths \(l_i\ge2\), and the vertices in cycle \(i\) all have degree \(d_i\). (Different degrees within a cycle cannot occur.) If \(t\) fixed vertices have moved stubs, the number \(h\) of such stubs is at least \(2t\), and \(t\le D_*s/2\): at each such vertex all its moved stubs are exactly those towards moved neighbors, whose orbit lengths are at least two. The lift has \(m=\sum_i d_i l_i+h\) moved stubs, in at most \(c=\sum_i d_i+h/2\) cycles.

In a pairing commuting with the lift, moved stubs pair among themselves. Their cycles are either paired with a cycle of the same length (with that many phase choices) or paired internally by the unique antipodal matching on an even cycle. The number of partial pairings of \(c\) cycles is at most \(4^c c^{c/2}\), by choosing the paired subset and then matching its members. The total product of phase choices is at most \(\prod_{\text{cycles }k}\sqrt{\mathrm{length}_k}\le(m/c)^{c/2}\). Thus the probability that a prescribed lift commutes with the pairing is at most \(C^m m^{c/2}N^{-m/2}\). Here the reciprocal normalization after the fixed stubs are paired is \([(N-1)(N-3)\cdots(N-m+1)]^{-1}\); its factors have geometric mean at least that of the entire odd factorial, at least \(N/(2\mathrm e)\). An odd \(m\) has probability zero.

There are at most \(2^s n^s/r!\) choices of \(\sigma\) with \(s,r\) (count the ordered cycle lengths and then divide by the orders of cycles and the factor \(r!\)), at most \(n^t/t!\) choices of the touched fixed vertices, and at most \((D_*!)^{s+t}\) bundle lifts per choice. Since \(m=O_{D_*}(s)\) and \(h\ge2t\), the bound for each lift is at most
\[
 C_{D_*}^s s^{\frac12\sum_i d_i+t/2}n^{-\frac12\sum_i d_i l_i-t}.
\]
Indeed the extra \(h-2t\) contributes only the factor \((s^{1/4}n^{-1/2})^{h-2t}\le1\) after absorbing degree-dependent constants. Now \(1/r!\le C^s/s^r\) since \(r\log(s/r)\le s/\mathrm e\). The factor with the cycle degrees, uniformly in their values, is
\[
 n^{s-\frac12\sum_i d_i l_i}s^{\frac12\sum_i(d_i-2)}
 \le n^{-\frac12\sum_i(d_i-2)(l_i-1)}
 \le n^{-(\delta-2)s/4}.
\]
The \(t\)-sum is at most \(\sum_t s^{t/2}/t!=\exp(\sqrt s)\), and the \(r\)-sum costs at most \(s\). Absorbing these factors shows that the probability of any automorphism moving exactly \(s\ge2\) is at most \((C_{D_*}n^{-(\delta-2)/4})^s\). The union of all supports has size at most twice the largest individual support, by averaging a uniform group element over its nonsingleton vertex orbits. Consequently this union has \(O(n^{-M})\) probability of exceeding a suitable fixed bound, for any \(M>0\).

**Colored canonical templates.** Use a finite simple graph \(T\) partitioned into a marked set \(A\) and a boundary \(B\), with ambient-degree labels \(\ell_v\in D\). Require at each marked vertex \(\deg_T(v)=\ell_v\), and at each boundary vertex \(2\le\deg_T(v)\le\ell_v\), with no edges inside \(B\). The saturated set consists of all \(A\) and the boundary vertices with \(\deg_T(v)=\ell_v\). Let \(J(T)\) be the group of label-preserving automorphisms fixing the nonsaturated vertices individually, without separately requiring \(A\) to be invariant. Call \(T\) closed if the union of the supports of \(J(T)\) is exactly \(A\). Let \(m(T)\) count all label-preserving automorphisms preserving \(A\) as a set. Write \(b(T)=|E(T)|-|V(T)|\), and \(p\) for the number of edges from \(A\) to \(B\). Then
\[
 b(T)=\sum_{v\in A}(\ell_v/2-1)+p/2-|B|
 \ge(\delta/2-1)|A|.
\]
The canonical template in a graph records all edges incident to its actual moved set \(A\). Every boundary vertex has at least two neighbors in \(A\), which follows by applying an automorphism moving one neighbor and fixing the boundary vertex. The canonical template is closed, and \(J(T)\) is the actual automorphism group. More generally, any template automorphism supported on saturated vertices extends by identity to the host, because every edge touching them is specified. Thus a closed template occurrence forces \(A\) into the true moved set.

If the true moved set is strictly larger, its canonical template has strictly greater excess. Indeed let \(U\) be the newly moved vertices, \(U_0=U\setminus(A\cup B)\), and \(R\) the truly new boundary. The change in excess is at least
\[
 \sum_{u\in U_0}(\ell_u/2-1)
 +\tfrac12\sum_{u\in U\cap B}(\ell_u-\deg_T(u)),
\]
because new edges cover every residual incidence at \(U\), and every \(r\in R\) has at least two neighbors in \(U\), contributing at least \(|R|\) beyond half the residual incidence sum. All old vertices and edges remain. The lower bound is positive unless all newly moved vertices are already saturated. In that exceptional case the true automorphisms are supported on the old saturated set and must belong to \(J(T)\), contrary to closedness. Here preservation of the old \(T\) follows even before knowing that \(A\) is setwise invariant: all incident edges at every saturated vertex are present in \(T\), so \(T\) is precisely the graph of edges incident to the old saturated set, and that entire set and the fixed remainder are preserved. Integrality makes the strict excess increment at least one.

An individual closed marked isomorphism type contributes the equivalent \(w(T)n^{-b(T)}\), where
\[
 w(T)=
 \frac{\prod_{v\in V(T)}\pi_{\ell_v}(\ell_v)_{\deg_T(v)}}
      {m(T)\overline d^{\,|E(T)|}}.
\]
Indeed the number of injective placements preserving degrees, modulo template symmetries, is \(\prod_j(n_j)_{\#\ell^{-1}(j)}/m(T)\). Specifying distinct stubs for each edge contributes the falling factorials; each prescribed pair costs asymptotically \(1/(n\overline d)\). Conditioning on simplicity adds a factor tending to one by the bounded-degree simplicity formula [Janson, as above]: only finitely many degrees changed and no prescribed edge can be duplicated by a residual pairing, since every prescribed edge touches \(A\). In a simple graph the stub realizations of a fixed placement are disjoint. Occurrences that are not canonical are negligible: with bounded true support there are only finitely many larger marked types, each with excess higher by at least one and each containing a bounded number of copies of the fixed template; large support is negligible by the tail above, even after multiplying by \(n^{|V(T)|}\). If the marked set is the true support, its incident edge record is unique. This proves the equivalent without cancellation.

For a property of \(J(T)\) with a finite closed witnessing template, the leading exponent is the smallest \(b(T)\) and the leading constant sums \(w(T)\) over its minimizers. The search is finite because \(b(T)\ge(\delta/2-1)|A|\), the boundary has at most \(D_*|A|/2\) vertices, and a finite witness gives an explicit excess cutoff. Large true support is negligible as above. For the two group properties a witness exists by taking the moved support of a finite \(j\)-regular graph with full automorphism group \(\Gamma\), for any \(j\in D\), using a finite regular realization theorem, as in the fixed-degree proof; for a modern construction and the distinction from Sabidussi’s oversight see [Akpanya et al., arXiv:2606.29768](https://arxiv.org/abs/2606.29768). This proves the formula; its minimizing types do not depend on the positive proportions because each template weight is strictly positive.

## 2. An exact \(V_4\) example with degrees 3 and 4

Let the degree-3 proportion be \(z\in(0,1)\) and put
\[
 x=\frac{6z+12(1-z)}{3z+4(1-z)}=\frac{12-6z}{4-z},
 \qquad
 F(x)=\frac{x^6}{288}+\frac{x^5}{48}+\frac{x^4}{32}
                +\frac{x^2}{8}+\frac{x}{4}.
\]
Then
\[
 \lim_n\Pr(\operatorname{Aut}G_n\cong V_4\mid V_4\hookrightarrow\operatorname{Aut}G_n)
 =\frac{F(x)}{F(x)+1/24}.
\]

Indeed \(V_4\) needs at least four moved vertices and all templates have excess at least half their moved size. The leading exponent of both events is two (the examples below realize it), attainable only with four degree-3 moved vertices and boundary vertices of template degree exactly two. In particular no boundary vertex is saturated, so the group fixes every boundary vertex individually, even boundary vertices with ambient degree three. On these four vertices the \(V_4\) action is either transitive regular or has two two-element orbits on which it flips the two pairs independently. In the transitive case no boundary pair can be setwise fixed, so the boundary is empty and the marked graph is \(K_4\), giving \(J(T)=S_4\).

In the second case each boundary vertex has one of the two marked pairs as its neighborhood, and between these pairs the edges are either all present (\(c=1\)) or all absent (\(c=0\)). Let \(a,b\in\{0,1\}\) indicate the two internal pair edges; the numbers of boundary vertices attached to these pairs are \(r_1=3-a-2c,\ r_2=3-b-2c\). Apart from \(c=a=b=1\) (again \(K_4\)), at least one of the pairs has a boundary vertex and is therefore preserved by \(J(T)\); the other pair is also preserved, and the independent flips give exactly \(V_4\). No extra interchange of the two pairs is possible in this group with the boundary fixed pointwise. The uncolored embedding symmetry factor is \(4r_1!r_2!\) if \(a\ne b\), twice that if \(a=b\). The latter interchange is allowed **only for counting embeddings**, where boundary vertices can be permuted along with the pairs. For the three \(c=0\) types the pairs can be \(00,01,11\), giving respectively \((r_1+r_2,m)=(6,288),(5,48),(4,32)\). For \(c=1\), types \(00,01\) give \((2,8),(1,4)\). Each boundary label has two prescribed incidences, so summing over degree labels gives \(\bigl(6z+12(1-z)\bigr)^{r_1+r_2}\); dividing by the uncolored factor is legitimate by counting injective placements of the uncolored pattern first. Since \(e(T)=6+r_1+r_2\), after removing the common factor \(z^4(3!)^4/\overline d^6\) the five weights are the five terms of \(F(x)\). The empty-boundary \(K_4\) adds \(1/24\) to the subgroup event only.

For a concrete transcendental limit, choose \(z=(12-4\mathrm e)/(6-\mathrm e)\in(0,1)\), so \(x=\mathrm e\). A nonconstant rational function with rational coefficients at a transcendental argument, wherever defined, is transcendental. To realize any chosen degree proportion with the right parity, use \(n_3=2\lfloor zn/2\rfloor\) vertices of degree 3 and the rest degree 4. Alternating between two different such proportions gives two different subsequential limits, since \(x\) is strictly decreasing in \(z\) and \(F\) is strictly increasing for \(x>0\). As a check, the same leading templates in the regular cubic model give \(F(2)=43/18\), hence \(172/175\).
