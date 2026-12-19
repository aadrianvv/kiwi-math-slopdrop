# Antipodal one-factorizations: a direct formula and exact regular group symmetries

**Scope and prior.** [Rodger, BCC17.5 (1999), Cameron compilation p. 42](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=42) asks for an easy one-factorization of the complete graph on \(2n\) vertices with a prescribed perfect matching doubled, such that every factor contains one copy of a doubled edge. The odd case is already elementary in Cameron's note. General existence (apart from the inevitable \(n=2\) exception) is already implied by C.-M. Fu's 1987 commutative Latin squares with holes of size 2, as stated explicitly by [Billington–Yazıcı–Lindner, Theorem 2.1](https://www.researchgate.net/publication/43478024_The_triangle_intersection_problem_for_K4_-_e_designs), and we make no priority claim for existence or for §1 as against inaccessible earlier construction details. The new target here is exact **regular action on both the vertices and the factors** in the group classes in §§2–5. In terms of the [Bonvicini–Buratti–Rinaldi–Traetta prescribed-missing-element problem, §3](https://iris.unimore.it/bitstream/11380/695468/9/BBRT_preprint.pdf#page=9), it classifies when the omitted element of an even starter can be the involution for every finite nilpotent group, and separately for all dicyclic groups. Their Lemmas 3.2 and 3.6 already give the direct-product lift and the cyclic affirmative range; those are not new. [Anderson’s symmetric sequencing theorem](https://msp.org/pjm/1976/64-1/pjm-v64-n1-p.pdf#page=22) gives an even starter whose specified completed matching is disjoint from the involution matching, which requires its missing vertex not to be that involution. No classification of every prescribed missing element or of arbitrary groups is claimed.

## 1. Direct formula for the original request

Label the doubled pairs by \(g\), writing the vertices \(g^0,g^1\). Factor \(F_{g,t}\), \(t=0,1\), contains copy \(t\) of the edge in its own pair. For odd \(n\), use \(g\in\mathbb Z_n\). In \(F_{g,t}\) pair each distinct \(\{i,2g-i\}\) of group indices by the two bit-preserving edges for \(t=0\) and the two bit-reversing edges for \(t=1\). Every distinct pair of group indices belongs to exactly one midpoint.

For even \(n\ge4\), put \(m=n-1\) and use \(\mathbb Z_m\cup\{\infty\}\) for the group indices. In \(F_{\infty,t}\) take the edges \(i^t (i+1)^{1-t}\) for all finite \(i\). For finite \(g\), write \(p=g-\tfrac12\), \(q=g+\tfrac12\) in \(\mathbb Z_m\). After its doubled edge, put
\[
  p^t\infty^{1-t}, \qquad \infty^t q^t, \qquad q^{1-t}p^{1-t}
\]
in \(F_{g,t}\); on the remaining finite groups use the same midpoint rule as in the odd case. This gives perfect matchings since \(p+q=2g\). Each finite adjacent group pair \(i,i+1\) gets two reversing edges in the infinity factors and two preserving edges at its midpoint. Each finite nonadjacent pair gets all four at its midpoint. Each \(\infty,i\) pair gets reversing edges in the factors where \(i=p\) and preserving edges where \(i=q\). These cases are disjoint, including \(m=3\). Translation of the finite indices gives a cyclic automorphism group of order \(n-1\), independently of any larger symmetry. For \(n=2\), using a doubled edge forces the other doubled edge, so the stipulated one per factor is impossible. The case \(n=1\) is immediate.

## 2. The regular-action condition and a lift

For a finite group \(G\) of order \(2n\) and an involution \(t\), double the edges \(\{x,xt\}\). Use left multiplication on vertices and label their two copies by \(x\) and \(xt\) so left multiplication acts on these labels. A factorization regular on both vertices and factors is equivalent to choosing a base factor with one copy of \(\{1,t\}\), then translating it by all of \(G\). A simple edge with difference \(x^{-1}y=u\ne t\) another involution has an orbit of size \(n\), so its presence would repeat it in two of these distinct factors. Thus \(t\) must be unique (and is then central). Conversely all other simple edge orbits have size \(2n\), indexed by \(\{u,u^{-1}\}\) for \(u\ne1,t\). The doubled-edge copies form their own free orbit. Therefore it is necessary and sufficient to partition \(G\setminus\{1,t\}\) into pairs whose oriented differences list \(G\setminus\{1,t\}\) once: an **even starter missing \(t\)**.

There is a useful normal-subgroup version of the product lift. Let \(N\lhd G\) have odd order, and suppose \(\overline G=G/N\) has an even starter missing \(\bar t\) and \(N\langle t\rangle\cong N\times C_2\) has an even starter missing \(t\). For any pair in the quotient starter choose lifts \(x,y\), and put \(d=x^{-1}y\). Use all pairs
\[
       \{x a,\ y d^{-1}a^{-1}d\}\qquad(a\in N).
\]
They partition the two corresponding vertex cosets, and the forward differences \(a^{-2}d\) range over \(Nd\) exactly once. Squaring is bijective on a finite odd-order group: every element has its unique square-root in its cyclic subgroup, and any square-root generates that same subgroup. The inverse differences cover the inverse coset. The quotient labels exclude \(1,\bar t\), so the remaining vertices and differences are exactly those to be covered in \(N\langle t\rangle\). A quotient of a group with unique involution by an odd-order normal subgroup again has a unique involution: an element lifting a quotient involution has order \(2\) times an odd integer and its odd-order divisor power is \(t\).

An onto homomorphism \(\epsilon:G\to\mathbb Z_2\) yields a necessary parity test. Among the remaining vertices, \(n-\epsilon(t)\) have parity one; this is also the number of oriented differences of parity one. Consequently \((n-\epsilon(t))/2\) pairs meet both parity classes. The count of parity-one vertices has the same parity as the number of mixed pairs; since the former count is even, one needs \(n-\epsilon(t)\equiv0\pmod4\).

## 3. All abelian groups and the cyclic-Sylow nilpotent case

First, \(C_2\times H\) for any odd-order finite nilpotent \(H\) admits an even starter missing \(t\) if and only if \(|H|\equiv1\pmod4\). Necessity is the parity test. For sufficiency, the cyclic case follows from [Bonvicini–Buratti–Rinaldi–Traetta, Lemma 3.6](https://iris.unimore.it/bitstream/11380/695468/9/BBRT_preprint.pdf#page=11): in \(C_{2n}\), take the \(n\)-extended Skolem sequence of order \(n-1\) from [Baker, 1995](https://doi.org/10.1002/jcd.3180030507), whose twice-occurring symbol \(j\) gives a pair at distance \(j\) and whose omitted position is \(n\). The trivial \(H\) needs no pairs.

For the other fundamental case \(H=\mathbb F_p^2\), take \(\theta(x,y)=(-y,x)\). Each nonzero \(\theta\)-orbit is \((a,b,-a,-b)\) with \(b=\theta a\). On its two layers use the following four pairs:
\[
  (0,a)(0,b),\quad (1,b)(1,-a),\quad
  (0,-a)(1,-b),\quad (0,-b)(1,a).
\]
Within each parity these give both sign classes of \(b-a\) and \(a+b\). Over the orbits all such classes occur once in each parity because \(\theta-I\) is invertible, commutes with \(\theta\), and \(\theta(b-a)=-(a+b)\).

Induct on \(|H|\). If a nontrivial Sylow \(p\)-subgroup has \(p\equiv1\pmod4\), take a normal subgroup \(N\) formed by an index-\(p\) subgroup there and all other Sylow subgroups. The quotient has order \(p\) and \(|N|\equiv1\pmod4\). Otherwise, whenever a Sylow subgroup has order \(p^a\) with \(a\ge2\), use a normal subgroup of index \(p^2\) in it, which exists by a normal series of the \(p\)-group with factors of order \(p\), and keep the other Sylow subgroups. Again \(|N|\equiv1\pmod4\), and the quotient of order \(p^2\) is cyclic or elementary abelian. Apply the lift in §2. If neither operation applies, \(H\) is a product of distinct prime cyclic groups and hence cyclic. This proves the claimed odd-group step.

Now let \(G\) be finite nilpotent with cyclic nontrivial Sylow \(2\)-subgroup, so \(G=C_{2^k}\times H\) with \(H\) odd nilpotent. The answer is exactly \(n=|G|/2\equiv0,1\pmod4\). If \(k=1\) this is the odd-group step; \(k=2\) is impossible by the parity test. If \(k\ge3\) and \(|H|\equiv1\pmod4\), use the quotient \(C_{2^k}\) and kernel \(H\) in §2. If \(|H|\equiv3\pmod4\), select a prime \(p\equiv3\pmod4\) dividing it and an index-\(p\) normal subgroup of its Sylow subgroup. This gives a normal subgroup \(N\) of \(H\) of index \(p\), with \(|N|\equiv1\pmod4\). The quotient \(C_{2^k}\times C_p\) is cyclic and its half-order is \(0\bmod4\). The lift gives the result. For a finite abelian group of even order, a unique involution is equivalent to a cyclic Sylow \(2\)-subgroup, completing the promised abelian classification.

## 4. Dicyclic groups

Let \(\mathrm{Dic}_m=\langle a,b: a^{2m}=1,\ b^2=a^m,\ b^{-1}ab=a^{-1}\rangle\), of order \(4m\), with \(t=a^m\) and \(m\ge2\). The answer is exactly that \(m\) is even. The quotient by \(\langle a\rangle\) gives the parity obstruction for odd \(m\).

For even \(m\), take the \(m-1\) cross pairs \(\{a^i,a^{2i}b\}\) for \(1\le i<m\), and the cross pair \(\{a^{2m-1},a^{2m-1}b\}\). Their differences cover the \(m\) inverse classes outside \(\langle a\rangle\), indexed by the exponent modulo \(m\), since \((a^i b)^{-1}=a^{i+m}b\). The unused vertices in \(\langle a\rangle\setminus\{1,t\}\) have exponents \(m+1,\ldots,2m-2\). Pairing the extremes successively gives odd difference classes \(1,3,\ldots,m-3\). In the other coset, the unused exponents comprise \(0\) and every odd exponent except \(2m-1\). Pair \(b\) with \(a^j b\), using either \(j=m-1\) or \(j=m+1\), both giving the remaining odd difference class \(m-1\). The first choice is used for \(m=2\). For \(m\ge4\) both are available, and after translating the omitted odd exponent \(2m-1\) to zero and dividing the exponent differences by two the two possible other omitted positions in \(C_m\) are \(m/2\) and \(m/2+1\). They have opposite parity. Choose the one allowed by Baker's extended Skolem theorem for order \(m/2-1\). Its pairs on the remaining odd exponents give each even difference class \(2,4,\ldots,m-2\) exactly once. For \(m=2\) this last pairing is empty. This proves the full dicyclic criterion; the \(Q_8\) affirmative case is already recorded in Bonvicini et al., §3.

## 5. All remaining finite nilpotent groups

**Theorem.** For a finite nilpotent group \(G\) of order \(2n\) and a designated antipodal involution \(t\), a factorization regular on both vertices and factors exists if and only if \(t\) is the unique involution and \(n\equiv0,1\pmod4\).

By the classical finite \(2\)-group theorem ([Conrad, Theorem 4.10](https://kconrad.math.uconn.edu/blurbs/grouptheory/genquat.pdf#page=8)), the only remaining groups with a unique involution are \(G=Q_{4m}\times H\), where \(m\ge2\) is a power of two, \(Q_{4m}=\mathrm{Dic}_m\) and \(H\) is odd nilpotent. Their half-order is always \(0\bmod4\). If \(|H|\equiv1\pmod4\), lift from \(Q_{4m}\) as in §2. Otherwise choose a normal subgroup of \(H\) of index \(p\) for a prime \(p\equiv3\pmod4\) dividing it. Its order is \(1\bmod4\). By the same lift it suffices to construct the required starter on \(Q_{4m}\times C_p\).

For \(m\ge4\), in the notation of §4 take all cross pairs
\[
  \{(a^i,h),(a^{2i}b,2h)\}\quad
  (0\le i<m,\ h\in C_p,\ (i,h)\ne(0,0)),
\]
and add \(\{(a^{2m-1},0),(a^{2m-1}b,0)\}\). The inverse of a cross difference with coordinates \((i,h)\) has coordinates \((i+m,-h)\), so the listed difference representatives are exact. In \(\langle a\rangle\times C_p\) the unused exponents are \(m,\ldots,2m-1\) on each fiber, except \((m,0)\) and \((2m-1,0)\). Pair by \((i,h)\leftrightarrow(3m-1-i,-h)\), which pairs all unused vertices and gives every inverse class with odd \(a\)-exponent except the class of \((a^{m-1},0)\). Indeed the positive differences in the first coordinates are \(1,3,\ldots,m-1\) once each as the first-coordinate pairs vary, and the difference in \(C_p\) runs through all values. In the \(b\)-coset the unused vertices are every odd exponent with every \(h\) except \((2m-1,0)\), and also \((0,0)\). Pair \((b,0)\) with \((a^j b,0)\) for \(j=m\pm1\), giving the missing odd class in either case. The rest of the odd exponents, after taking \(2m-1\) as zero and halving exponents, constitute \(C_m\times C_p\) with holes at zero and at \((m/2,0)\) or \((m/2+1,0)\). This group is cyclic and these candidate holes have opposite parity under its mod-two map. Choose the Baker-compatible candidate, obtaining all even \(a\)-exponent differences except the identity and the involution, as required.

For \(m=2\) and \(p>3\), put \(s=-2\) in \(C_p=\mathbb F_p\) and fix \(u\ne0\). Choose \(v:\mathbb F_p\to\{0,1\}\) satisfying \(v(h)=v(-h)\), \(v(0)=1\), \(v(u)=0\), \(v(su)=1\); these specifications are compatible. Select cross representatives of exponent \(0\) and of exponent \(3-2v(h)\) at each \(h\). The latter choices cover the odd-exponent inverse classes because \(v\) is even. For each representative \((i,h)\ne(0,0)\) pair \((a^i,h)\) with \((a^{2i}b,2h)\); for the missing \((0,0)\) cross class pair \((a^3,0)\) with \((a^3b,0)\). The unused vertices on the \(a\)-side have exponents \(2\) and \(1+2v(h)\) at each nonzero \(h\), and none at zero. Let \(\sigma\) be multiplication by \(s\) on \(\mathbb F_p^\times\), with the images of \(u\) and \(w=u/s\) interchanged. Pair exponent \(2\) at \(h\) with exponent \(1+2v(\sigma(h))\) at \(\sigma(h)\). Oriented so their first coordinate difference is exponent one, these labels have second coordinate
\[
     (2v(\sigma(h))-1)(\sigma(h)-h).
\]
Before the interchange the labels were a permutation of the nonzero elements, because the sign is even and \(s-1\ne0\). After the interchange the label at \(u\) becomes zero. The label at \(w\) stays unchanged: its raw difference changes from \((s-1)w\) to \((s^2-1)w=-(s-1)w\), and its sign also reverses by \(v(u)=0,v(su)=1\). Thus the sole missing odd class is represented by \((a,\ell)\) with \(\ell=(s-1)u\ne0\).

On the \(b\)-side the unused vertices are the odd exponents except \((3,0)\), and also \((0,0)\). Pair \((b,0)\) with \((a^3b,\ell)\), whose difference is \((a,\ell)\). The rest of the odd rows give a cyclic \(C_2\times C_p\) with omissions \((0,0)\) and \((0,\ell)\) after taking exponent three as zero. Its nonzero omitted position is even in cyclic coordinates. Since \(p\equiv3\pmod4\), this is exactly admissible for Baker at order \(p-1\), producing the even differences.

Finally \(Q_8\times C_3\) has the following integer certificate. Use labels \(3j+h\), where \(j=0,\ldots,7\) enumerates \(1,i,j,k,-1,-i,-j,-k\) in that order, and \(h=0,1,2\). The pairs are
\[
(1,2),(3,6),(5,16),(4,20),(7,10),(17,23),
(8,9),(13,18),(19,21),(11,15),(14,22).
\]
Their two differences, in the same order, are
\[
(1,2),(21,9),(14,13),(10,23),(15,3),(6,18),
(16,5),(8,19),(17,4),(7,20),(11,22).
\]
Both the vertex labels and the difference labels therefore exhaust the labels other than \(0,12\). This finishes the nilpotent theorem.