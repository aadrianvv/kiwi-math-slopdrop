# Exact higher-rank antipodal sizes between one-third and one-half dimension

**Source and scope.** Naszódi–Szilágyi–Weiner, [*Higher rank antipodality*, arXiv:2307.16857v3, §1.1](https://arxiv.org/pdf/2307.16857#page=4), first posted 2023 and [published in Mathematika in 2025](https://doi.org/10.1112/mtk.70046), ask for the maximum size \(A(d,k)\) of a rank-\(k\) antipodal set in \(\mathbb R^d\), and also for the strict variant \(A_{\rm str}(d,k)\). Their Theorem 2 already gives \(A(d,k)=d+1\) for \(k>d/2\); their introductory example explicitly singles out the possible six-point rank-two set in dimension four. We determine an exact linear strip below their threshold. The planar obstruction below is a weak-inequality cousin of [McMullen–Shephard (1968)](https://doi.org/10.1112/S0025579300002473)'s centrally symmetric neighborliness bound; see also [Linial–Novik, introduction and Lemma 2.1](https://arxiv.org/pdf/math/0507280) for the classical strict concentration connection. The new application is to affine simplex images and the strict variant, where the upper argument must allow equality in the concentration inequality. Targeted searches did not locate this exact strip or a campaign duplicate. This is a different question from minimizing the number of strictly antipodal pairs.

For clarity, a \(q=k+1\) element subset of \(X\) is witnessed by an affine map \(F:\operatorname{conv}X\to\Delta_{q-1}\) taking its points bijectively to the simplex vertices. In the strict version no other point of \(X\) maps to one of those vertices. This agrees with the source's projection presentation: any such map factors as orthogonal projection onto the orthogonal complement of its linear kernel and an affine isomorphism onto a geometric simplex. There is no condition that nonselected points map to the interior; they only must avoid simplex vertices.

**Theorem.** For integers \(d,k\) with \(d/3<k\le d/2\),
\[
 A(d,k)=d+2,\qquad
 A_{\rm str}(d,k)=
 \begin{cases}
 d+1,&d=2k,\\
 d+2,&d>2k .
 \end{cases}
\]
At \(d=2k\) the weak extremizer is unique up to affine equivalence, the free sum of two centered \(k\)-simplexes. In particular \(A(4,2)=6\) and \(A_{\rm str}(4,2)=5\). The endpoint \(d=3k\) is genuinely different for the weak maximum: a free sum of three centered \(k\)-simplexes gives \(A(3k,k)\ge3k+3\). No exact maximum at or below that endpoint is claimed.

## 1. A necessary concentration inequality

Write \(X=\{x_1,\ldots,x_n\}\) and let \(\mathcal G\) be the space of affine dependences \(z\), so \(\sum z_i=0\) and \(\sum z_i x_i=0\). Identify \(\Delta_{q-1}\) with the vectors in \(\mathbb R^q\) of nonnegative coordinates summing to one. Given any \(q\)-element index set \(S\), assign \(F(x_i)=e_i\) for \(i\in S\) with coordinates of the target indexed by \(S\). Applying \(F\) to an affine dependence and taking the \(\ell^1\) norm gives
\[
 \sum_{i\in S}|z_i|\le\sum_{i\notin S}|z_i|
 \quad(z\in\mathcal G).
 \tag{1}
\]
Here the left side is the norm of \(\sum_{i\in S}z_i e_i\), and the right side bounds the norm of its negative \(\sum_{i\notin S}z_i F(x_i)\), since each \(F(x_i)\) has norm one. This is necessary even for weak rank-\(k\) antipodality.

## 2. The two-dimensional obstruction, including ties

**Lemma.** If a real vector subspace of \(\mathbb R^n\) of dimension at least two obeys (1) on all \(q\)-element sets, then \(3q\le n\).

Take a two-dimensional subspace \(W\). View each coordinate restriction to \(W\) as a vector \(v_i\in W^*\). Ignore identically zero coordinate vectors, leaving \(m\le n\) nonzero vectors (with multiplicities). Every nonzero element of \(W\) has at least \(2q\) nonzero coordinates: otherwise the largest \(q\) magnitudes account for more than half the total, by averaging the largest magnitudes over its support. Thus \(m\ge2q\); in fact \(m>2q\) because a nonzero coordinate of \(W\) can be annulled on a line in \(W\). The multiplicity of any single projective direction in \(W^*\) is at most \(m-2q\), by applying the support bound to a nonzero element of \(W\) that annihilates that direction.

Suppose \(3q>n\), hence also \(3q>m\). In cyclic order of the projective directions of the \(m\) coordinate vectors, partition the list into three consecutive nonempty blocks of sizes differing by at most one. Choose the cyclic start in an open gap, and each of the other two cut lines in an open gap if the neighboring directions differ, or at the repeated direction if the cut splits its multiplicity. The three cut lines are distinct: the multiplicity bound \(m-2q\le\lfloor m/3\rfloor\) follows from \(q>m/3\), and a run split by two cuts would contain an entire block plus the two flanking elements. Each block has at most \(q\) members, and at least one has fewer than \(q\).

Choose nonzero \(z^{(1)},z^{(2)},z^{(3)}\in W\), viewed as linear forms on \(W^*\), with kernels the three cut lines and \(z^{(1)}+z^{(2)}+z^{(3)}=0\). This is possible: any representatives of the three distinct form directions satisfy a dependence with all coefficients nonzero, so absorb those coefficients into the representatives. In each of the three open projective sectors, exactly one of the three nonzero evaluations has the sign opposite to the other two, hence its magnitude is the sum of the others and is largest. The labels of these largest forms on the three sectors are different: crossing a cut changes which of its two nonvanishing, opposite-signed forms is largest. At the cut the same two forms tie, so repeated coordinates split across a cut can be assigned to their prescribed blocks. Thus every block \(S_j\) can be labeled with one of the three forms \(z^{(j)}\), so its elements take the largest magnitude of the three at their indices. In particular
\[
 \sum_{j=1}^3\sum_{i\in S_j}|z^{(j)}_i|
    =\frac12\sum_{j=1}^3\|z^{(j)}\|_1.
\]
But each block contributes at most half its labeled form's norm by (1), extending to a \(q\)-set if needed. For the smaller block the inequality is strict: its form is nonzero and has at least \(2q\) nonzero magnitudes, so the extension can add positive mass. This contradiction proves the lemma.

If \(X\) had at least \(d+3\) points, retain any \(d+3\) (the property is inherited by subsets). Its space of affine dependences has dimension at least two, even if the affine hull of this subset is smaller than \(d\). The lemma prohibits \(3q>d+3\), which is precisely \(k>d/3\). This gives both stated upper bounds \(d+2\) before the special strict improvement below.

## 3. One-dependence construction and the strict exception

Suppose an \(n=d+2\) point configuration spans \(\mathbb R^d\), with a single affine dependence \(c\) up to scale. Normalize so that its positive weights and magnitudes of negative weights each sum to one. For a prescribed \(q\)-set \(S\), let their respective masses on \(S\) be \(a\) and \(b\). The necessary condition (1), here \(a+b\le1\), is also sufficient. Set \(R=1-a-b\), and let \(u\) be the uniform probability vector in the target. Give all *unselected* positive points the common image
\[
 \frac{\sum_{i\in S,\ c_i<0}|c_i|\,e_i+R u}{1-a}
\]
and all unselected negative points the common image
\[
 \frac{\sum_{i\in S,\ c_i>0}c_i\,e_i+R u}{1-b}.
\]
An expression with zero denominator corresponds to an empty class and is unused. Unselected zero-weight points can map to \(u\). All these values are probability vectors and the signed weighted sum of all images is zero. Hence they extend to an affine map, as preserving the one affine dependence is the only compatibility condition. The image of the convex hull lies in the simplex by convexity. If \(R>0\), all unselected images are strictly inside the simplex, so this witness is strict.

Let \(N=d+2\), \(r=\lfloor N/2\rfloor\) and \(s=N-r\). Take the free sum of centered \((r-1)\)- and \((s-1)\)-simplexes in complementary linear subspaces, meaning the convex hull of the union of their vertex sets. It has the unique dependence assigning \(+1/r\) on the first simplex and \(-1/s\) on the second (both barycenters are zero). Its \(N\) points are vertices: an exposing linear functional in one subspace can uniquely maximize at a chosen simplex vertex with positive value and vanish on the other subspace. Since \(q\le r\), the \(q\) largest magnitudes have sum \(q/r\le1\), giving the weak lower bound. For \(q<r\) everything is strict. If \(q=r<s\) (odd dimension at the largest allowed rank), equality occurs only when the selected set is the entire smaller simplex. Then all unselected vertices are of the other sign and the formulas send them to the barycenter of the target, giving a strict witness also in that case.

If \(d=2k\), any weak configuration of size \(d+2=2q\) must have all magnitudes equal in each nonzero affine dependence, since the \(q\) largest sum to at most half the total. The space of dependences must then be one-dimensional (a larger space could annihilate one coordinate), with \(q\) positive and \(q\) negative entries. This is precisely the preceding free sum's dependence, up to permutation and scaling, and the point configurations are affinely equivalent because their affine value spaces are the same. For strictness choose one positive and \(q-1\) negative points, and let \(e_i\) be the target vertex of the chosen positive point. In its target coordinate, the weighted sum of the positive images is at least \(1/q\) from this point alone. The selected negative images contribute zero to that coordinate, so the unique unselected negative point must contribute at least \(1/q\). Its full weight is \(1/q\), forcing its image to be \(e_i\), contrary to strictness. A \(d\)-simplex, on the other hand, is strict by assigning the selected images and giving every remaining vertex the target barycenter. This completes the size and uniqueness claims.

## 4. The one-third boundary construction

Take three \(k\)-simplexes in independent \(k\)-dimensional linear subspaces of \(\mathbb R^{3k}\), each centered at the origin. For any \(q=k+1\) chosen vertices of their free sum, assign the distinct target vertices to them. In each simplex complete its partial assignment to a bijection with the target vertex set. The three resulting affine maps all send the origin to the target barycenter (they send equal averages to equal averages). Their linear parts therefore combine on the direct sum with this common constant part, giving one affine map to \(\Delta_k\) on the whole convex hull. This produces \(3(k+1)=d+3\) points of weak rank \(k\). The same construction works for any prescribed number of complementary factors, but does not assert a matching upper bound away from the stated high-rank strip.