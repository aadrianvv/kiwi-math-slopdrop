# Exact rare automorphism-group laws in random regular graphs

Fix \(d\ge3\) and a finite abstract group \(\Gamma\), and let \(G_{n,d}\) be uniform on simple labeled \(d\)-regular graphs, with \(dn\) even. There are effectively computable nonnegative integers \(a_{\supset}\le a_{=}\) and positive rational constants \(C_{\supset},C_{=}\), depending only on \(d,\Gamma\), such that
\[
 \Pr(\Gamma\hookrightarrow\operatorname{Aut}(G_{n,d}))\sim C_{\supset}n^{-a_{\supset}},
 \qquad
 \Pr(\operatorname{Aut}(G_{n,d})\cong\Gamma)\sim C_{=}n^{-a_=}.
\]
In particular Cameron's conditional probability tends to \(0\) when \(a_=>a_{\supset}\), and otherwise to \(C_=/C_{\supset}\in\mathbb Q\). The group is abstract, not a prescribed permutation action on some labels. The result is for the fixed-degree model in the question, including all fixed \(d\ge3\); it is not a statement about every other random graph model.

**Source and priority.** [Peter Cameron, BCC17.13 / DM355, 17th BCC (1999), problem-list printed p.44](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=44) and [his problem page](https://webspace.maths.qmul.ac.uk/p.j.cameron/pjcatbcc.html) ask whether the rational conditional limit in his [1980 dense graph theorem](https://research-portal.st-andrews.ac.uk/p/en/research-outputs/on-graphs-with-given-automorphism-group) extends to random regular graphs of degree \(d>2\). The 1980 abstract explicitly takes a subgroup abstractly isomorphic to \(\Gamma\). [McKay–Wormald 1984](https://users.cecs.anu.edu.au/~bdm/papers/AutomSpecDeg.pdf) and [Wormald 1986](https://research.monash.edu/en/publications/a-simpler-proof-of-the-asymptotic-formula-for-the-number-of-unlab/) use incident-edge orbits to bound random-regular symmetries; ordinary asymmetry is not new. We give a short support-tail bound in that vein and use it to derive finite *saturated* support-template weights and the two rare-event equivalents. Searches for the literal question, for regular conditional automorphism-group proportions, and for asymptotic laws of the full group did not locate the stated extension. The regular realization input at the end credits the modern repaired construction, not a new realization theorem.

## 1. Uniform tails for the total moved support

Use the ordinary pairing model with \(d\) stubs per vertex and condition on simplicity, whose probability tends to \(\exp(-(d^2-1)/4)>0\) for fixed \(d\) (e.g. [Wormald's survey, Theorems 2.1–2.2](https://users.monash.edu/~nwormald/papers/regsurvey.pdf#page=6)). Uniformly over specified simple \(e\)-edge subgraphs \(F\),
\(\Pr(F\subseteq G_{n,d})\le C_d(C_d/n)^e\). Indeed, prescribe the stub realization of each edge in at most \(d^{2e}\) ways. The denominator for a prescribed set of pairs is \((dn-1)(dn-3)\cdots(dn-2e+1)\). For \(e\le dn/2\) the geometric mean of these largest \(e\) factors is at least that of all \(dn/2\) factors, which is at least \(dn/(2\mathrm e)\) since \((2m-1)!!\ge m!\). If the edges cannot be realized, the probability is zero. Divide by the positive simplicity probability.

We claim that for every \(a\ge2\) the probability that some automorphism moves exactly \(a\) vertices is at most
\[
 \left(C_d n^{-(d-2)/4}\right)^a.
 \tag{1}
\]
Fix a cycle type on the moved vertices, with \(c_j\) cycles of length \(j\ge2\), \(t=\sum_j c_j\le a/2\), and \(\sum_j j c_j=a\). There are at most \(n^a/\prod_j c_j!\) permutations of this type. The number \(t!/\prod_j c_j!\) of orderings of the lengths is at most \(2^a\), since they are compositions of \(a\). Also \(t!\ge(t/\mathrm e)^t\ge a^t\exp(-C a)\), because \(t\log(a/t)\le a/\mathrm e\). Thus the permutation count is bounded by \(C^a n^a/a^t\), uniformly even when cycle lengths are unbounded. There are at most \(2^a\) cycle types of total moved size \(a\).

For one such permutation \(\pi\), count possible \(\pi\)-invariant subgraphs consisting of all edges incident to the moved vertices, with degree exactly \(d\) at each moved vertex. Let \(f\) count internal edge orbits other than antipodal pairs within a single moved vertex cycle, and let \(s\) count edge orbits from a moved cycle to a fixed vertex. For every moved vertex cycle assign \(d\) marked slots. An internal orbit between two cycles consumes at least one degree at every vertex of each cycle; an orbit within a single cycle other than its antipodal pairs consumes two at every vertex of that cycle. Thus each of the \(f\) orbits may be designated by two slots, and antipodal orbits and orbits to fixed vertices each by one slot. There is only one possible antipodal orbit within a given even-length vertex cycle, and none within an odd one. In particular \(2f+s\le dt\). Choose unused/paired/antipodal/exterior slot types in at most \(C_d^a\) ways and pair the internal slots in at most \((da)^f\) ways. For each internal pair choose one relative offset along one of its prescribed cycles, thereby determining the edge orbit; for a pair of lengths \(L,L'\), once the first endpoint in one cycle is fixed, there are at most \(L'\) choices. Within one cycle its length is likewise an upper bound. The total offset factor is at most \(\prod_{\text{cycles }i}L_i^d\le\exp(da)\), since any charged cycle owns an incidence slot of the pair. For each exterior slot the fixed endpoint gives at most \(n\) choices. Ignoring infeasible encodings is harmless. This bounds the number of candidates for fixed \(f,s\) by \(C_d^a a^f n^s\). Every exterior edge orbit has at least two edges. If there are \(p\) exterior edges the entire incident graph has \(e=(da+p)/2\ge da/2+s\) edges, and \(e\le da\).

Combining the counts, all choices of parameters (only polynomially many in \(a\) besides the cycle types), and the subgraph bound gives an upper bound of the form
\[
 C_d^a n^{-(d/2-1)a} a^{\max(f-t,0)}
 \ \le\ C_d^a n^{-(d-2)a/4}.
\]
Here \(f-t\le(d/2-1)t\le(d-2)a/4\) and \(a\le n\). This proves (1). It uses neither an involution assumption nor a bound on the allowed cycle lengths. Let \(S(G)\) be the union of the supports of all automorphisms. A uniform element of this finite group moves on average at least \(|S(G)|/2\) vertices, since on each orbit of size at least two the probability that a given vertex is fixed is the reciprocal of the orbit size. By summing (1), for every \(M>0\) there is a fixed integer \(L=L(d,M)\) with \(\Pr(|S(G_{n,d})|>L)=O_{d,M}(n^{-M})\).

## 2. Canonical finite templates and the strict excess rule

A template \(T\) is a finite simple graph with marked set \(A\) of potentially moved vertices, all of degree \(d\), and remaining vertices \(B\), each with at least two and at most \(d\) neighbors in \(A\); there are no edges inside \(B\). Let \(B_0=\{b\in B:\deg_T b=d\}\). Call \(A\cup B_0\) the saturated set. All edges incident to it are specified in any regular graph containing the template. Define \(J(T)\) to be the group of permutations of the saturated set preserving the template and fixing \(B\setminus B_0\) individually. In defining this group do **not** artificially fix \(A\) setwise; this follows from the next test. Call \(T\) closed if the union of supports of \(J(T)\) equals \(A\). Let \(m(T)\) be the number of automorphisms of the finite graph \(T\) preserving \(A\) setwise, possibly permuting the marked boundary; this is the embedding symmetry factor, not the group \(J(T)\). The empty template is allowed.

In a realization \(G\), take \(A=S(G)\), \(B=N(A)\setminus A\), and keep just the edges incident to \(A\). Each vertex in \(B\) has at least two neighbors in \(A\): an automorphism moving one such neighbor fixes the outside vertex and moves that neighbor to another. In a \(d\)-regular graph containing a template, every element of \(J(T)\) extends as the identity outside its saturated set because every edge touching that set has already been specified. Thus for the actual support template the group is exactly \(\operatorname{Aut}(G)\), and the template is closed. Conversely, an occurrence of a closed template guarantees that its entire \(A\) is moved by some automorphisms of the host, so \(A\subseteq S(G)\).

Write \(v(T)=|A|+|B|\), \(e(T)=|E(T)|\), \(a(T)=e(T)-v(T)\). Let \(p\) be the number of \(A\)-to-\(B\) edges. Since \(p\ge2|B|\), we have
\[
 a(T)=(d/2-1)|A|+p/2-|B|\ \ge\ (d/2-1)|A|.
 \tag{2}
\]
If a closed template occurs and the actual moved set \(A'=S(G)\) is strictly larger than its marked set \(A\), let \(T'\) be the actual support template. Then
\[
 a(T')\ge a(T)+1.
 \tag{3}
\]
To see this, put \(P=A'\setminus A\), \(P_1=P\setminus B\), and let \(B_1\) be the new boundary vertices, those of \(T'\) outside \(A\cup B\cup P\). Every \(B_1\)-vertex has at least two neighbors in \(P\) and none in \(A\). All old vertices and edges remain, so the number of new vertices is \(|P_1|+|B_1|\). The number of new edges is half the sum of \(d-\deg_A u\) for \(u\in P\), plus half the number of edges from \(P\) to outside \(A'\); the latter adds at least \(|B_1|\). The excess increase is therefore at least
\[
 (d/2-1)|P_1|+\tfrac12\sum_{u\in P\cap B}(d-\deg_A u).
\]
It is positive unless \(P\subseteq B_0\). If \(P\subseteq B_0\), every automorphism is supported on the recorded saturated set \(A\cup B_0\), hence lies in \(J(T)\), which contradicts closedness and \(P\ne\varnothing\). As excess is integral, (3) follows.

## 3. Exact template equivalents and the conditional limit

For a fixed closed template \(T\), the probability that the actual support template is isomorphic to \(T\), respecting \(A\), is
\[
 (w(T)+o(1)) n^{-a(T)},\qquad
 w(T)=\frac{\prod_{u\in V(T)}(d)_{\deg_T u}}{m(T)d^{e(T)}}\in\mathbb Q_{>0},
 \tag{4}
\]
where \((d)_j=d(d-1)\cdots(d-j+1)\). The number of candidate copies is \((n)_{v(T)}/m(T)\). For each copy, the fixed-edge probability is asymptotic to \(n^{-e(T)}\prod_u(d)_{\deg_T u}/d^{e(T)}\): choose distinct stubs at each vertex in the stated falling-factorial number of ways, and force the prescribed pairs. The remaining configuration has degree sequence \(d\) except at finitely many vertices, with bounded maximum degree. Its simplicity probability has the same positive limit as the original one by the bounded-degree pairing enumeration (the two normalized excess-degree and squared-error parameters have the same limits; see the bounded-degree case of [McKay–Wormald's enumeration](https://users.cecs.anu.edu.au/~bdm/papers/nickcount.pdf)). No new residual edge can duplicate a prescribed edge, because every prescribed edge touches \(A\), whose residual degrees are zero. On the simple event, the stub choices for a given copy are disjoint because its edges each have a unique realized stub pair.

Thus the expected number of occurrences is the right side of (4). If a copy occurs and \(S(G)\) equals its marked set, the copy is unique as an embedded marked graph: all \(d\) edges incident to \(A\) are specified. The expected count of copies with larger actual support is \(o(n^{-a(T)})\). For \(|S(G)|\) bounded by a fixed \(L\), sum over the finitely many actual enlarged templates \(T'\); each has strictly larger excess by (3), and only boundedly many contained copies of the fixed \(T\). Their expected occurrence counts are \(O(n^{-a(T)-1})\) by the same subgraph bound. For \(|S(G)|>L\), bound the number of copies by \(n^{v(T)}\) and use (1) and its total-support consequence with any \(M>a(T)+v(T)+1\). This proves (4).

We now obtain a finite formula. For a property \(\mathcal P\) of the full abstract automorphism group, let \(a_\mathcal P\) be the minimum \(a(T)\) among closed templates with \(J(T)\) satisfying \(\mathcal P\), and let \(C_\mathcal P\) be the sum of \(w(T)\) over the minimizing marked isomorphism types. Whenever a finite member is known, (2) makes this a finite search: one template of excess \(E_0\) bounds the minimum from above, and only \(|A|\le E_0/(d/2-1)\), \(|B|\le d|A|/2\) need be checked. Moreover
\(\Pr(\operatorname{Aut}(G_{n,d})\text{ has }\mathcal P)\sim C_\mathcal P n^{-a_\mathcal P}\).
Indeed for any fixed \(L\) large enough all minimizing types are included, (4) sums over the finitely many types and the others have at least one greater excess, and the total-support tail with \(M>E_0\) allows such a fixed \(L\) while making the neglected probability smaller.

For the theorem's two properties a finite witness exists. By [Akpanya–Goertzen–Weiß, arXiv:2606.29768, §4, Theorem 4.18](https://arxiv.org/pdf/2606.29768#page=21), there is a finite simple \(d\)-regular graph whose full automorphism group is \(\Gamma\). This modern construction also corrects the oversight in Sabidussi's old arbitrary-degree argument; for \(d=3\) Frucht's theorem already suffices. Taking the actual support template of that finite graph gives a closed witness with \(J(T)\cong\Gamma\), as checked in §2. For the trivial group the empty template works. Apply the finite formula separately to \(J(T)\cong\Gamma\) and to \(\Gamma\hookrightarrow J(T)\). Their minimum exponents are ordered by inclusion, both positive weights have explicit rational formulas, and division gives the claimed limit.