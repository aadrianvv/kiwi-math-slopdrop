# Eventual equivalence of cyclic and linear stable Kneser chromatic numbers

Research draft, 17 December 2026. Main contribution: a general cyclic-to-linear reverse comparison at large ground size and a finite exact deficiency formula, not just the consequent new parameter families.

For positive integers \(n,k,r,s\) with \(k,r,s\ge2\), write \(L_n\) for the \(r\)-uniform Kneser hypergraph on the *almost \(s\)-stable* \(k\)-subsets of the line \([n]\): distinct elements \(i,j\) obey \(|i-j|\ge s\). Write \(C_n\) for the corresponding cyclic version: \(s\le |i-j|\le n-s\). In either case an \(r\)-edge comprises \(r\) pairwise disjoint \(k\)-sets. Equivalently, a proper coloring partitions the allowed \(k\)-sets into families with matching number at most \(r-1\). These are the conventions in [Meunier, *The chromatic number of almost stable Kneser hypergraphs*](https://cermics.enpc.fr/~meuniefr/StableKneserHypergraphs.pdf#page=6), 2011, whose original Conjecture 2 is for \(s\ge r\), \(n\ge sk\).

**Theorem.** Set \(M=1+k(k-1)[s-1+k^2(r-1)]\). Then
\[
\chi(C_n)=\chi(L_n)\qquad\text{for every }n\ge s M. \tag{1}
\]
In fact the common eventual value is computable from a single finite defect. For \(0\le m\le M\), partition all almost \(s\)-stable \(k\)-sets of \([m]\) into finitely many (nonempty) classes \(\mathcal F_i\) with matching numbers \(\nu_i\le r-1\), and let \(\lambda(m)\) be the minimum possible \(\sum_i\nu_i\). The empty family has \(\lambda(m)=0\). Put
\[
D=\max_{0\le m\le M}(m-\lambda(m)).
\]
Then for every \(n\ge\max(r,s)M\),
\[
\chi(C_n)=\chi(L_n)=\left\lceil\frac{n-D}{r-1}\right\rceil. \tag{2}
\]
In particular each fixed \((k,r,s)\) admits a finite test for the eventual exact predicted value, and for the original all-\(n\) claim if one additionally tests the finite range below \(\max(r,s)M\). The algorithm is uniform in the input triple. It does not prove the predicted identity simultaneously over all triples, nor is the finite test claimed to be efficient.

## 1. A bounded core of an optimal coloring

The cyclic family is a subfamily of the linear family, so \(\chi(C_n)\le\chi(L_n)\). Either instance has a coloring with at most \(\lfloor n/(r-1)\rfloor\) colors for \(n\ge r-1\): partition the ground set into blocks of size \(r-1\) except the last of size between \(r-1\) and \(2r-3\), and color by the first block hit. Earlier colors have a transversal of at most \(r-1\) vertices, and the last is supported on fewer than \(rk\) vertices. Thus an optimal coloring with \(c\) colors satisfies \(c(r-1)\le n\).

Maintain a residual ground set \(R\) of size \(m\) and integer caps \(a_i\) with \(\nu(\mathcal F_i|R)\le a_i\), initialized at \(R=[n]\), \(a_i=r-1\). Write \(\mathcal F_i|R\) for the original sets of color \(i\) contained entirely in \(R\). If \(m\ge k\) and some vertex \(v\in R\) has degree strictly greater than
\(k a_i\binom{m-2}{k-2}\) in \(\mathcal F_i|R\), remove \(v\) from \(R\) and reduce this one \(a_i\) by 1. Such a move has \(a_i\ge1\). Indeed, if \(\mathcal F_i|_{R\setminus\{v\}}\) still had an \(a_i\)-matching, its union \(U\) would have \(ka_i\) vertices. At most \(|U|\binom{m-2}{k-2}\) original sets could contain \(v\) and meet \(U\). The high degree would supply a set through \(v\) avoiding the matching, a contradiction. Thus the invariant holds at every step. At termination define \(h_i=r-1-a_i\); one unit of exactly one \(h_i\) was created per removed vertex, so
\[
\sum_i h_i=n-m,\qquad \sum_i a_i=c(r-1)-n+m\le m. \tag{3}
\]

If \(m<k\), the core is already small. Otherwise, every residual color has maximum degree at most \(ka_i\binom{m-2}{k-2}\); the union of any maximal matching is a cover on at most \(ka_i\) vertices. It follows that its number of sets is at most \(k^2a_i^2\binom{m-2}{k-2}\). Summing and using \(\sum_i a_i^2\le(r-1)m\) gives an upper bound \(k^2(r-1)m\binom{m-2}{k-2}\) for all allowed \(k\)-sets on \(R\). On the other hand each ground vertex has at most \(2(s-1)\) forbidden neighbors on the original circle (or line), so at most \(m(s-1)\) unordered forbidden pairs lie in \(R\). The allowed count is at least \(\binom mk-m(s-1)\binom{m-2}{k-2}\). Divide the resulting inequality by \(m\binom{m-2}{k-2}\) to get
\[
\frac{m-1}{k(k-1)}\le s-1+k^2(r-1),\qquad m\le M.
\]
All degree and count bounds are in the original coordinates, even if the surviving \(R\) has a very uneven gap profile.

## 2. Cut at a surviving gap, then restore the spent capacities

For a linear instance, put \(R\) in inherited linear order. Its order-preserving embedding from \([m]\) sends almost \(s\)-stable \(k\)-sets to originally allowed sets, since coordinate gaps can only expand. For a cyclic instance with \(n\ge sM\), when \(m\ge2\) some successive cyclic gap between surviving vertices is at least \(s\) (the gaps sum to \(n\)). Cut there to order \(R\) linearly. If two ordinal positions in \([m]\) differ by at least \(s\), the corresponding forward arc is at least that large, and the reverse arc contains the cut gap of length at least \(s\). Consequently the same ordinal embedding sends each almost \(s\)-stable \(k\)-set of \([m]\) to a cyclically \(s\)-stable \(k\)-set in the original coloring. It is injective on positions and therefore preserves pairwise disjointness. For \(m<k\) no embedding condition is needed.

The compressed \([m]\) thus has a coloring of its almost stable sets with matching caps \(a_i\). Append an abstract line tail of length \(n-m\), with exactly \(h_i\) tail positions labeled \(i\) by (3). Color an almost stable set avoiding the tail by the compressed coloring; every set meeting the tail is colored by the label of its first tail position. Any disjoint collection of sets of color \(i\) contains at most \(h_i\) tail-meeting members, because their chosen tail witnesses are distinct. Its remaining members number at most \(a_i\), hence in total at most \(r-1\). This is a proper coloring of \(L_n\) with at most \(c\) colors, proving (1).

## 3. The exact eventual finite defect

The compressed line classes have \(\sum_i\nu_i\le\sum_i a_i\); empty classes can be discarded. Thus \(D\ge m-\lambda(m)\ge m-\sum_i a_i =n-c(r-1)\). This proves the lower bound in (2). For linear instances the lower bound also applies for \(r-1\le n<\max(r,s)M\), since there is no cut-gap requirement. For \(n<r-1\) the same lower bound is trivial: \(D\ge r(k-1)\ge r\), as checked below.

For the upper bound fix some \(m\le M\) and partition attaining \(D=m-\lambda(m)\). There are at most \(\lambda(m)\le m\le M\) nonempty classes (each has a positive matching number and \(D\ge0\)). Let \(c=\lceil(n-D)/(r-1)\rceil\); for \(n\ge rM\) it is at least \(M\). Use these classes as the core of the first \(m\) positions of the line, adding empty classes until there are \(c\) in total. A class of matching number \(\nu_i\) has \(r-1-\nu_i\) tail slots, altogether at least \(c(r-1)-\lambda(m)\ge n-m\). Label the appended \(n-m\) positions with any allocation within these caps. The same tail-witness proof makes this a proper coloring. This proves (2).

For the usual prediction write \(D_0=\max(r,s)(k-1)\). Certainly \(D\ge D_0\): for the \(s(k-1)\) contribution take an empty stable family of that order; for the \(r(k-1)\) contribution take \(m=rk-1\le M\) and one class, of matching number at most \(r-1\). Thus every fixed triple either has \(D=D_0\), giving the predicted eventual formula, or \(D>D_0\), giving infinitely many exceptional \(n\) in suitable residues modulo \(r-1\). Enumerating partitions up to \(M\) and, if necessary, finitely many smaller cyclic instances decides the separate fixed-triple questions. No claim is made about the cost of this enumeration.

## 4. Consequence and precise prior boundary

[Peng Chen, *On the chromatic number of almost \(s\)-stable Kneser graphs*, arXiv:1711.06621v1, Corollary 1, p. 8](https://arxiv.org/pdf/1711.06621#page=8) states the exact **line** formula \(\lceil(n-s(k-1))/(r-1)\rceil\) for \(s=\alpha 2^q\), \(2^q\ge r\), \(n\ge sk\). Its Lemma 3 pads a line by a constant number of private positions per color to lower the required matching size. Our padding uses possibly unequal amounts with the same principle; the new ingredients are the uniform bounded core in the original cyclic geometry and the cut. Here is an independent check of the line statement **at our stated threshold**, using only Chen's same paper Theorem 5 (the exact almost \(s\)-stable graph case \((r=2,n\ge sk)\)), so no cyclic-product premise is needed.

For a power \(R=2^q\) and stability \(S\) divisible by \(R\), write \(u=(n-S(k-1))/(R-1)\). We claim the exact line formula whenever \(u\ge S+q-1\). For \(q=1\) this is the graph result. For \(q>1\), write \(R=2r_0\), \(S=2s_0\), and suppose a bad coloring with at most \(c=\lceil u\rceil-1\) colors, adding unused labels to make \(c\) available. Let \(m_0=(r_0-1)c+s_0(k-1)+1\). The inner normalized budget
\[
\frac{m_0-s_0(k-1)}{r_0-1}=c+\frac1{r_0-1}>u-1\ge s_0+(q-1)-1
\]
meets the induction threshold. Every almost-2-stable \(m_0\)-set has ordinal gaps at least 2, so its almost-\(s_0\)-stable \(k\)-sets embed as almost-\(S\)-stable sets in the original line. The inner exact formula gives monochromatic \(r_0\)-matchings there, since its normalized budget exceeds \(c\). Color each \(m_0\)-set by the available matching color. We have
\(n-2(m_0-1)=(R-1)u-2(r_0-1)c>c\), and \(c\ge1\) implies \(n\ge2m_0\). By the outer almost-2-stable graph theorem two disjoint \(m_0\)-sets get the same color, producing an \(R\)-matching. This proves the claim.

For general \(r\le R=2^q\) and \(s\) divisible by \(R\), let \(u=(n-s(k-1))/(r-1)\). If \(r<R\) and there were a coloring with \(c=\lceil u\rceil-1\) colors, append \(R-r\) private tail positions per color. The resulting line instance on \(n'=n+(R-r)c\) positions has matching caps \(R-1\). But its normalized budget is
\[
u_R=\frac{n'-s(k-1)}{R-1}
=c+\frac{r-1}{R-1}(u-c)>c\ge u-1.
\]
When \(n\ge sM\), the definition of \(M\) gives \(u\ge s k^3(k-1)\ge 2s\ge s+q\) (since \(s\ge2^q\)). Thus \(u_R\ge s+q-1\), and the power-of-two line result is a contradiction. If \(r=R\) use that result directly, with the same initial bound on \(u\).

Together with (1) this proves Meunier's predicted **cyclic** value for all \(k\) and all \(s\) divisible by \(2^{\lceil\log_2 r\rceil}\) when \(n\ge sM\), without relying on any cyclic product statement. For example this gives \(r=3,s=4\) and every \(k\ge2\) in that range; the arbitrary \(k\) is essential, since \(k=2\) was treated separately.

This is not the earlier cyclic product assertion. [Daneshpajouh, arXiv:2509.22026, pp. 2–3](https://arxiv.org/pdf/2509.22026#page=2) records a gap in the old cyclic product Lemma 4 of Meunier (also listed on [Meunier's own publications page](https://fred-meunier.github.io/Publications.html)) and proves certain fixed \((r,s)\) pairs by a different vector-stable construction. Those new pairs have \(r=2^{m+1}\), \(s=3\cdot2^m\) with the additional stated size/residue restrictions, and do not include \(r=3,s=4\). [Liu–Turevskii–Wang–Yan, arXiv:2606.24863v3, Theorem 1.5 and §7.2](https://arxiv.org/pdf/2606.24863v3#page=3) instead treat a cyclic regime where the matching multiplicity is at least a positive fraction of \(n\), the ground-set size; their §7.2 explicitly distinguishes the fixed matching-multiplicity regime. For the graph case \(r=2\), the eventual statement is already known (Jonsson for \(s\ge4\), [Chen–Parker–Zerbib, arXiv:2607.12912](https://arxiv.org/abs/2607.12912) for \(s=3\) and large \(n\), as well as the classical even-stability results). No general eventual equality with the line, nor the explicit uniform finite core and defect above, was found in the targeted prior screen. No general formula for all \((n,k,r,s)\) is claimed.

## 5. General almost-complete hosts with bounded local exclusions

**Host version.** Let \(G\) be a \(k\)-uniform hypergraph on \(n\) vertices, where every missing \(k\)-set contains an edge of some graph \(H\) of maximum degree at most \(\Delta\) on that vertex set. It need not be the case that every \(k\)-set containing an edge of \(H\) is missing. Write \(KG^r(G)\) for the hypergraph on the \(k\)-edges of \(G\) with its \(r\)-edges consisting of pairwise disjoint edges of \(G\). Set
\[
M_\Delta=1+k(k-1)[\Delta+k^2(r-1)],\qquad
D_G=\max_{R\subseteq V(G),\ |R|\le M_\Delta} \bigl(|R|-\lambda(G[R])\bigr),
\]
where \(\lambda(G[R])\) is the minimum sum of matching numbers over partitions of the edges of \(G[R]\) into classes of matching number at most \(r-1\). Then, for \(n\ge r M_\Delta\),
\[
\chi(KG^r(G))=\left\lceil\frac{n-D_G}{r-1}\right\rceil .
\]

For the lower bound apply the same pruning from §1 to an optimal coloring of the host edges. For a residual set of size \(m\), at most \(\Delta m\) pairs of \(H\) lie in that set, so there are at least \(\binom mk-\Delta m\binom{m-2}{k-2}\) host edges on it for \(m\ge k\). The degree and color caps are unchanged; the same division now gives \(m\le M_\Delta\). The residual partition has sum of matching numbers at most \(c(r-1)-n+m\), and hence gives \(D_G\ge n-c(r-1)\). For the upper bound choose a maximizing \(R\), color its induced edges by an optimal partition for \(\lambda(G[R])\), and allocate at most \(r-1-\nu_i\) exterior vertices of each color \(i\) to the new color pool \(c=\lceil(n-D_G)/(r-1)\rceil\). The nonempty core classes number at most \(\lambda(G[R])\le |R|\le M_\Delta\), so there is room for this pool because \(n\ge rM_\Delta\). Its total exterior allocation capacity is at least \(n-|R|\). Color any host edge meeting the exterior by the label of its first exterior vertex in a fixed ordering. Disjointness enforces the same cap as in §2. Thus the exact chromatic number of these almost-complete hosts is determined by bounded induced cores, without any assumption about the geometry or periodicity of \(H\).
