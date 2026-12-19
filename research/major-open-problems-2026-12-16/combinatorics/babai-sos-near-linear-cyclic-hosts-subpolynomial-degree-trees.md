# Near-linear induced tree hosts in every sufficiently large cyclic group

**Companion to the elementary-abelian tree-host result.** [Babaï–Sós (1985), Theorem 7.1 and Remark 7.2, pp. 110–111](https://real.mtak.hu/110564/1/1-s2.0-S0195669885800019-main.pdf#page=10) give an induced embedding of each \(n\)-vertex tree in a suitable Cayley graph of every group of order \(>n^2\), suggest \(n^{1+o(1)}\), and say they cannot improve the quadratic bound even for cyclic groups. We obtain the near-linear threshold for bounded or subpolynomial maximum degree, **in every cyclic group above the threshold**, with one connection set for the whole degree-capped tree class at each order. This does not treat unrestricted tree degrees or give a linear bound.

**Theorem.** Let \(n\ge2\), \(\Delta\ge1\), and use the absolute BCLR dilation constant \(L_0\) from the companion. Set
\[
 d=\lceil\log_2(3n)\rceil,\qquad
 L=\min\{d,L_0(1+\lceil\log_2\Delta\rceil)\}.
\]
Let \(S\subset[-2^d+1,2^d-1]\setminus\{0\}\) be the set of integer signed sums of between \(1\) and \(L\) distinct powers from \(1,2,\ldots,2^{d-1}\), and put \(s=|S|\). For every integer \(N>384n(s+1)^2\), a single Cayley graph on \(\mathbb Z/N\mathbb Z\) contains induced copies of all \(n\)-vertex trees of maximum degree at most \(\Delta\). Its degree is at most \(s(4s+2)\).

**Proof.** The binary gadget and [Bhatt–Chung–Leighton–Rosenberg (1992), Theorem 6.1](https://fanchung.ucsd.edu/mypaps/fanpap/108hyperembed.pdf#page=7) give an injection from each such tree into \(\{0,1\}^d\) with edge Hamming lengths at most \(L\), exactly as in the companion. Regard these binary vectors as integers \(x(v)\in[0,2^d)\); every edge's signed integer difference lies in the *same* set \(S\). Root the tree. Its type \(A(v)\) consists of its depth parity and its incoming difference \(t_v=x(v)-x(\operatorname{parent}(v))\), or a blank for the root. Use the full type set of cardinality \(m=2(s+1)\). For distinct \(u,v\) of opposite parities, with \(b=x(v)-x(u)\), adjacency is equivalent to \(t_v=b\) or \(t_u=-b\), ignoring blanks. This follows from injectivity of \(x\); all edges have opposite parities.

Choose a power of two \(q\) with \(m\le q<2m\) and assign distinct \(a_A\in\mathbb F_q\) to the types. In the cyclic group \(\mathbb F_{q^2}^{\times}\), fix a primitive \(\theta\) and label type \(A\) by \(\theta+a_A\). The nonidentity quotient of two distinct labels uniquely determines their ordered pair: equality of two such quotients gives
\[
 (\theta+a)(\theta+d)=(\theta+c)(\theta+b).
\]
Since \(1,\theta\) are linearly independent over \(\mathbb F_q\), this gives \(a+d=c+b\) and \(ad=cb\), hence \(\{a,d\}=\{c,b\}\) as multisets. The case \(a=b\) is excluded, so \(a=c,b=d\). This is the classical Bose–Chowla Sidon construction; no choice of a distinguished cyclic isomorphism is needed. If \(r_A\in[0,q^2-2]\) is an integer representative of the image under any cyclic isomorphism to \(\mathbb Z/(q^2-1)\mathbb Z\), then nonzero **integer** differences of the \(r_A\) also determine their ordered pair.

Write \(B=2^{d+1}\), and send \(v\) to \(x(v)+B r_{A(v)}\) modulo \(N\). Use the connection set consisting of the residues of
\[
 b+B(r_D-r_A),\qquad
 b\in S,\quad A,D\text{ opposite parity},\quad
 \bigl(t_D=b\ \text{or}\ t_A=-b\bigr).
\]
It is symmetric by reversing the ordered types and \(b\), and excludes zero. For each \(b\) and each prescribed parity of \(A\), there are \((s+1)+(s+1)-1\) eligible ordered pairs, giving the degree bound. Since \(2^d<6n\), \(q<4(s+1)\), and \(N>384n(s+1)^2\), we have \(N>2Bq^2\). All labels lie in \([0,Bq^2)\) and all displayed differences in \((-Bq^2,Bq^2)\). Thus equality modulo \(N\) of two such differences is ordinary equality. Because the base differences lie in \((-2^d,2^d)\), ordinary equality first forces equality of the base differences and then equality of the auxiliary differences. The latter is nonzero for an allowed generator and recovers exactly the ordered types. The connection rule is consequently equivalent to true adjacency, and the map is injective by the same separate-coordinate argument.

Finally \(s\le\sum_{j\le L}2^j\binom{d}{j}\). For fixed \(\Delta\) this is a fixed power of \(\log n\). For \(L/d\to0\), use \(s+1\le 2^{\,L+dH_2(L/d)}=2^{o(d)}\), with the binary entropy bound valid for \(L\le d/2\). Thus the threshold is \(n^{1+o(1)}\) whenever \(\Delta=n^{o(1)}\). As in the companion there is also a fixed subquadratic exponent whenever \(\Delta\le n^c\) for sufficiently small absolute \(c>0\): choose \(c\) with \(2L_0c<1/2\) and \(2[2L_0c+H_2(2L_0c)]<1\). For an explicit cyclic product host one can instead retain the binary integer residue modulo \(2^d\) and the labels directly in \(\mathbb F_{q^2}^{\times}\); since \(q\) is even the product is cyclic. The integer packing above is what gives every sufficiently large cyclic order.

**Priority fence.** [Souop–Bitjoka, §12](https://arxiv.org/html/2609.01486v3#S12) and the later [abelian-host Question 1.2](https://arxiv.org/html/2611.38607v1#S1) discuss existential linear hosts; their unrestricted lower bound does not preclude this degree-restricted, near-linear theorem. The cyclic conclusion uses the same incoming-type mechanism as the elementary-abelian companion and is not a separate problem count.
