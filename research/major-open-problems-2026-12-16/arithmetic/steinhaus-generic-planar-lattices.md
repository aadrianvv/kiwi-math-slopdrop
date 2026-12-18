# Steinhaus sets for all planar lattices with independent Gram entries

**Theorem (ZFC).** Let \(B\) be a real invertible \(2\times2\) matrix and put \(\Lambda=B\mathbb Z^2\). If the three distinct entries of its Gram matrix \(B^{\mathsf T}B\) are linearly independent over \(\mathbb Q\), then there is a set \(S\subset\mathbb R^2\) meeting every isometric image of \(\Lambda\) in exactly one point, including reflected and arbitrarily translated images. No measurability, Baire property, or boundedness is asserted.

The hypothesis is invariant under change of lattice basis and similarity: an integral basis change gives an invertible rational linear transformation on the three-dimensional space of Gram matrices, and scaling multiplies the three entries by the same nonzero scalar. In normalized shape coordinates the excluded set is a countable union of rational affine lines. Thus the theorem applies to Lebesgue-almost every planar shape and to a dense \(G_\delta\) set of shapes.

**Original problem and antecedents.** [Jackson–Mauldin, JAMS 15 (2002), 817–856](https://doi.org/10.1090/S0894-0347-02-00400-9) solved Steinhaus's exact all-isometry question for the square lattice and left other planar lattices open in their closing remarks (p. 856). Their [2003 survey](https://doi.org/10.2178/bsl/1058448676), Theorem 2.11, treats certain rational-aspect rectangular lattices. [Chan–Mauldin, *Steinhaus tiling problem and integral quadratic forms*, §1](https://sites.math.unt.edu/~mauldin/papers/no140.pdf#page=1) explicitly formulates the same existence problem for a fixed arbitrary lattice and dimension. The theorem here concerns all planar Gram matrices of rational rank three, disjoint from the square/rational rectangular cases and from the imaginary-quadratic ideal-lattice result. It uses Jackson–Mauldin's circle rigidity Lemma 1.5 and the coordinate-hull method of their §2, with a different local principle. A targeted check of the classical articles, later Steinhaus-set and common-tiling literature, and the terms “generic lattice”, “almost every lattice”, and “Gram” did not locate this generic set-theoretic theorem. This does not establish an all-planar or measurable theorem.

## 1. Local finite avoidance along an irrational direction

Normalize by similarity so
\[
 Q(x)=|Bx|^2=x_1^2+2t x_1x_2+s x_2^2,\qquad s>t^2,
 \qquad
 G=\begin{pmatrix}1&t\\t&s\end{pmatrix},
\]
where \(1,t,s\) are linearly independent over \(\mathbb Q\). Write \(D=Q(\mathbb Z^2\setminus\{0\})\) for the forbidden positive squared distances and \(W=\operatorname{span}_{\mathbb Q}(1,t,s)\). Thus \(D\subset W\).

**Local lemma.** In any isometric copy \(L\) of \(\Lambda\), given finitely many points \(y\notin L\) and finitely many affine lines and points to avoid, one can find \(x\in L\) outside these exclusions with \(|x-y|^2\notin D\) for all the given \(y\).

Use the coordinates of \(L\), so the candidate has coordinates \(u\in\mathbb Z^2\), and for each fixed \(y\) the difference \(x-y\) has squared length \(Q(z+u)\) for a fixed \(z\notin\mathbb Z^2\). If one of \(Q(z),(Gz)_1,(Gz)_2\) is outside \(W\), the condition \(Q(z+u)\in W\) puts the integers \(u\) on at most one affine line, or has no solutions. Indeed
\[
 Q(z+u)-Q(u)=Q(z)+2u_1(Gz)_1+2u_2(Gz)_2.
\]
In \(\mathbb R/W\) this is an affine \(\mathbb Q\)-linear equation. A rational linear functional on the span of its three coefficients detects a nonzero slope if there is one, and if both slopes vanish the nonzero constant forbids every solution.

In the remaining case write the coefficients in the basis \(1,2t,s\). For rational constants \(a_i,b_i,c_i\), any conflict \(Q(z+u)=Q(m)\), \(m\in\mathbb Z^2\), entails
\[
\begin{split}
m_1^2&=u_1^2+2a_1u_1+2b_1u_2+c_1,\\
m_1m_2&=u_1u_2+a_2u_1+b_2u_2+c_2,\\
m_2^2&=u_2^2+2a_3u_1+2b_3u_2+c_3. \tag{1}
\end{split}
\]
In particular \((Gz)_1=a_1+t a_2+s a_3\) and \((Gz)_2=b_1+t b_2+s b_3\).

Fix an irrational \(r>0\) not parallel to any of the finitely many excluded lines in the coordinates of \(L\), including those found above. Take \(u=(k,\lfloor rk\rfloor)\). If (1) holds on an unbounded subsequence, expanding the two positive square roots gives
\[
 |m_1|-u_1\longrightarrow a_1+b_1 r,\qquad
 |m_2|-u_2\longrightarrow b_3+a_3/r .
\]
Both limits are integers; rationality and irrational \(r\) imply \(b_1=a_3=0\), \(a_1,b_3\in\mathbb Z\), with the integer differences eventually exactly \(a_1,b_3\). The middle equation has positive leading term \(u_1u_2\), so for all large such \(u\) the signs of \(m_1,m_2\) agree. Comparing its linear terms with \((u_1+a_1)(u_2+b_3)\), dividing by \(k\), and using irrationality gives \(a_2=b_3\), \(b_2=a_1\). Consequently \(Gz=G(a_1,b_3)^{\mathsf T}\), contrary to \(z\notin\mathbb Z^2\). Each of the finitely many \(y\) therefore excludes at most finitely many points of the chosen sequence; the excluded geometric lines and points do likewise. This proves the lemma.

## 2. Countable hulls and the finitely many lines from older grades

Identify the plane with \(\mathbb C\) and, after an initial fixed orthogonal change, take the generator vectors to be \(1,t+i\sqrt{s-t^2}\). Let \(K\subset\mathbb R\) be the real algebraic closure of \(\mathbb Q(t,s)\) inside \(\mathbb R\). It is countable and real closed. Set \(F=K(i)\). A hull is a set \(C=b+aF\) with \(|a|=1\). Each is countable, and any two distinct members \(x,y\) determine the hull as \(x+(y-x)F\). All hull-internal squared distances are in \(K\). Each image \(L\) of \(\Lambda\) sits in one such hull: take \(b\) to be the image of 0 and \(a\) the image of the unit direction under the orthogonal part of the isometry; use also that \(F\) is closed under conjugation. In each hull there are at most countably many such images, since an image is given by its points corresponding to 0 and 1 and one orientation sign.

For \(y\notin C\), the points \(x\in C\) with \(|x-y|^2\in K\) lie on at most one line. In fact, in the coordinates of \(C\), three noncollinear such points have coordinates in \(K\). Subtracting their distance equations would determine the two coordinates of \(y\) by an invertible \(K\)-linear system, contrary to \(y\notin C\).

Fix a well-ordered transcendence basis \(\mathcal T\) of \(\mathbb R/K\), with no assumption on the cardinality of the continuum. For \(B'\subset\mathcal T\), write \(K_{B'}\) for the reals algebraic over \(K(B')\); it is real closed, each element is supported on a finite \(B'_0\subset B'\), and \(K_{B'}\) is countable for finite \(B'\). Well-order the finite subsets of \(\mathcal T\) by reverse lexicographic comparison: the greatest element of the symmetric difference belongs to the later set. This is a well-order, by representing a finite subset as a finite descending Cantor sum of powers of \(\omega\). Give each hull the least grade \(A\) for which \(C\subset K_A^2\). Existence follows by supporting \(b,a\) on finitely many basis elements. There are at most countably many hulls of a given grade.

For \(q\in A\) let \(B_q=\{v\in\mathcal T:v<q\}\cup\{v\in A:v>q\}\). Every finite support earlier than \(A\) is a subset of some \(B_q\) (take its greatest difference from \(A\)); conversely every finite subset of \(B_q\) is earlier. A grade-\(A\) hull has at most one point in \(K_{B_q}^2\), since a hypothetical pair would have a finite joint support inside \(B_q\) and would determine the whole hull there.

Suppose selected points from earlier grades have no squared distance in \(D\) between distinct points. For any actual lattice image \(L\subset C\) in a current grade-\(A\) hull, the points \(x\in L\) with \(|x-y|^2\in K\) for at least one earlier selected \(y\notin C\) lie in finitely many lines. For each \(K_{B_q}\) separately, if these points could not be covered by two lines, choose three pairs \((x_j,y_j)\) successively, each new \(x_j\) outside the lines of the previous centers \(y_i\). This gives three distinct points, three distinct centers, and three positive squared radii in \(K\). The three interpoint squared distances of the trial triangle \(x_1x_2x_3\) are in \(D\), since all three are members of \(L\). The triangle of centers has no side squared length in \(D\), so cannot be congruent to it. [Jackson–Mauldin, Lemma 1.5, JAMS p. 820 / PDF p. 4](https://sites.itservices.cas.unt.edu/~mauldin/papers/no122.pdf#page=4) makes the set of possible ordered triples for those three circles and the prescribed three side lengths finite. They allow the trial triangle to be collinear. All defining squared-distance equations have coefficients in \(K_{B_q}\). A finite real solution set of polynomial equations over a real closed subfield is contained in that subfield: isolate each solution in a rational open box disjoint from the other solutions and apply real closed field elementarity. Thus \(x_1,x_2,x_3\in K_{B_q}^2\), contradicting the grade. There are at most two lines per \(q\), and no old-grade points when \(A\) is empty.

## 3. The countable stage at each grade

Maintain two invariants: distinct selected points have squared distance outside \(D\), and every still-unprocessed hull has at most one selected point. Both hold initially and at limits once proved at each grade.

List the hulls in current grade \(A\) as \(C_0,C_1,\dots\), possibly a finite list. Form disjoint candidate pools \(P_j\) with specified home hull \(C_j\). In a single sequence list infinitely often the demand to select a candidate in each actual lattice image \(L\subset C_j\), for each \(j\). For that demand choose an unused point in \(L\), avoiding squared distances in \(K\) to any earlier-grade selected point outside \(C_j\), and to each previous candidate outside \(C_j\). The earlier-grade points forbid only finitely many lines by §2, and each previous candidate outside \(C_j\) forbids at most one line. By the unprocessed-hull invariant there is at most one old point in \(C_j\), also excluded so that the pool points are new. Finitely many lines and points cannot cover a full-rank planar lattice. Therefore each pool meets every actual lattice image in its home hull infinitely often.

For any current \(C_j\), at most one point \(w_j\) of this hull belongs to the earlier-grade selection or to other pools combined. Two old ones are excluded by the invariant. In any other putative pair, consider the later candidate in the chronological sequence (old points are earlier than all candidates). The other point is at squared distance in \(K\) because both are in \(C_j\). The avoidance rule forces the other point into the later candidate's home hull, which is different from \(C_j\); then both hulls share two points, impossible. We call \(w_j\), when it exists, the visitor of \(C_j\).

Now process the \(C_j\) in order. Remove from \(P_j\) all existing visitors \(w_i\) of earlier hulls \(C_i\), \(i<j\); these are finitely many points. Retain \(w_j\) as a prescribed point in \(C_j\) if it has already been selected; otherwise it is not available as an extra point. Enumerate the actual lattice images \(L\) in \(C_j\). Skip a demand if \(L\) already contains a chosen point of \(C_j\). If not, all finitely many earlier choices in this hull, including any prescribed visitor, are outside \(L\). By the local lemma there are infinitely many points of \(L\) that avoid distance conflicts with this finite set. We need such a point in the pool, so strengthen its formation as follows: when constructing the pools in the preceding single sequence, list each pair consisting of \(L\subset C_j\) and a finite subset \(Y\subset C_j\setminus L\) infinitely often, and use the local lemma with \(Y\) along with the finite forbidden lines and points. This is a countable list, since \(C_j\) is countable. Consequently there is a pool point after the finite deletion for every unfilled demand. Adjoin it. The resulting full selection in \(C_j\) has no internal conflict and hits every image there.

To check the first global invariant, new points are always selected from their own home pools. Their conflicts with old points in the same hull or with a selected visitor were excluded by the local lemma. They avoided squared distances in \(K\), hence in \(D\), to older-grade points outside their home hull. For two new points of different home pools with \(i<j\), the \(j\)-point cannot belong to \(C_i\), because it would be the visitor \(w_i\) removed from \(P_j\). If the \(i\)-point belongs to \(C_j\), it is the prescribed visitor and has already been treated. Otherwise each is outside the other's home, and the later candidate avoided distance in \(K\) to the earlier. This covers all pairs.

For the second invariant, any two points added in this grade lie in \(K_A^2\), so their common hull if any has grade at most \(A\). If an older-grade point and a new one shared a future hull, their squared distance would be in \(K\); the candidate avoidance rule would put the older point in the new point's home hull too, forcing equality of the two hulls. This is impossible for a future hull. The induction is complete.

The full union \(S\) meets every lattice image by the stage of its hull and never contains two points in one, since such a pair would have squared distance in \(D\).
