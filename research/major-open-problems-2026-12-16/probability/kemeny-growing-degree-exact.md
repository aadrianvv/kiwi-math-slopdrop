# Exact leading Kemeny extremum when the regular degree grows

A companion to the cubic Aldous–Fill result. Let \(K(G)\) be the Kemeny constant of simple random walk on a simple connected \(d\)-regular graph of order \(n\), and let \(K_{\max}(n,d)\) be its maximum over all such graphs. Put \(M=d+1\), \(k=\lfloor n/M\rfloor\), \(r=n-kM\), and
\[
H_j(n,M)=\frac{(j-1)n^2}{4}-\frac{M^2j(j-1)(j-2)}{12}\qquad(j\ge1).
\]
In particular \(H_1=0\). Define the deterministic function
\[
Z(n,d)=
\begin{cases}
0,&k=1,\\
\tfrac12 H_k,&k\ge2,\ d\text{ even},\\
H_k,&k\ge2,\ d\text{ odd},\ r>0,\\
\max\{\tfrac12H_k,H_{k-1}\},&k\ge2,\ d\text{ odd},\ r=0.
\end{cases}
\]

**Theorem.** Uniformly for \(d\ge5\), \(n\ge d+1\), and \(nd\) even,
\[
\frac dn Z(n,d)-1\ \le\ K_{\max}(n,d)\ \le\
\frac dn Z(n,d)+O(n^2d^{-2/3}) .
\tag{1}
\]
The implicit constant is absolute. In particular this is a joint leading-order extremum for every growing-degree sequence, even if \(n/d\) oscillates. Write \(\beta_d=1\) for odd \(d\) and \(\beta_d=1/2\) for even \(d\). There is also the uniform smooth estimate
\[
\frac{K(G)}{n^2}\le \frac{\beta_d d}{6M}
 \left(1-\frac{M^2}{n^2}\right)+O\!\left(\frac{\log d}{d}\right).
\tag{2}
\]
For \(d\to\infty\), \(n/d\to\infty\), the optimal constants in (2) are \(1/6\) for odd degrees and \(1/12\) for even degrees. At \(n=k(d+1)\) with odd \(d\), (1) retains the discrete change caused by the parity of all minimum-mass blocks; one must not smooth it out when \(n/d\) stays bounded. These bounds concern the \(\tau_0\) part of [Aldous–Fill Open Problem 6.14, p. 217](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=217). They do not prove the conjecture for all fixed degrees.

## 1. Forest-weighted representation

Write \(S(G)=\sum_{\{u,v\}}R_G(u,v)\) for the unordered resistance sum. The commute identity gives \(K(G)=dS(G)/n\). For any spanning tree \(T\) and edge \(e\in T\), let \(A_e\) be one side of \(T-e\), \(s_e=|A_e|\), \(c_e=|\partial_G A_e|\), and let \(w_e=s_e(n-s_e)\). Then
\[
S(G)=\mathbb E_T\sum_{e\in T}\frac{w_e}{c_e}.
\tag{3}
\]
Here \(T\) is uniform over all spanning trees. Indeed, the number of spanning two-forests separating fixed \(u,v\), divided by the number of spanning trees, equals \(R_G(u,v)\); this is the linear coefficient of the weighted tree enumerator upon adding a parallel edge \(u v\) of variable conductance, by the grounded matrix-tree theorem and the determinant lemma. A two-forest of shores \(A,B\) has exactly \(|\partial_G A|\) representations as \(T-e\). Summing over unordered pairs gives (3). We prove a deterministic upper bound for the expression inside (3) for every \(T\).

For real \(q>0\), let \(F_T(q)=\sum_{e:c_e\le q}w_e\). In particular
\[
F_T(\infty)=\sum_{\{u,v\}}d_T(u,v)\le (n^3-n)/6.
\tag{4}
\]
For example, the last bound follows by induction deleting one leaf and using that the sum of distances from any point in an \(n\)-vertex tree is at most \(n(n-1)/2\); the \(i\)-th ordered distance starting with the root at \(i=0\) is at most \(i\).

## 2. Small-cut mass and the median reserve

Fix \(q\le d/5\). Contract all edges with \(c_e>q\) in \(T\); the remaining quotient \(T_q\) is a tree, with positive integer vertex masses \(m_i\), sum \(n\), and quotient degrees \(b_i\). Removing a quotient edge gives the corresponding original cut. Every \(G\)-edge leaving the original vertex set of a quotient node crosses at least one of its incident selected cuts, and the degree sum and simplicity give
\[
m_i(M-m_i)\le q b_i. \tag{5}
\]
The same simplicity inequality for either shore of a selected cut implies that each shore has at least \(M\) vertices: for an integer \(1\le m\le d\), \(m(M-m)\ge d>q\). In particular every branch at every quotient node has mass at least \(M\).

Call a quotient node small if \(m_i<M\). Then (5) gives \(b_i\ge5\) for every small node. The tree degree sum bounds the number of small nodes by one third of the number of leaves (all of which are not small). There are at most \(n/M\) not-small nodes, so even including the possible singleton quotient,
\[
|V(T_q)|\le 4n/(3M),\qquad \sum_i b_i\le 8n/(3M).
\tag{6}
\]

The quantity \(F_T(q)\) is the weighted Wiener sum of the quotient: \(\sum_{i<j}m_im_j\) plus the sum of \(m_jm_\ell\) for each quotient node \(i\) strictly between \(j,\ell\). Allocate a budget \(m_im_jm_\ell/M\) to each unordered triple of distinct nodes. A collinear triple can use its own budget whenever the middle node is not small. At a small middle node with \(b\ge5\) branches of masses \(A_1,\ldots,A_b\) the aggregate deficit is at most \(\sum_{u<v}A_uA_v\). The noncollinear triples with this exact median, one point in each of three different branches, have budget
\[
\frac1M\sum_{u<v<w}A_uA_vA_w
\ \ge\ \frac{b-2}{3}\sum_{u<v}A_uA_v
\ \ge\ \sum_{u<v}A_uA_v.
\]
Every such triple has a unique median, so there is no double charge. Hence
\[
F_T(q)\le \sum_{i<j}m_im_j+\frac1M\sum_{i<j<\ell}m_im_jm_\ell .
\]
Compare with the expansion of \(n^3/(6M)\). Pair terms satisfy
\[
\sum_{i<j}m_im_j\le
\frac1{2M}\sum_{i<j}(m_i+m_j)m_im_j+
\frac{nq}{2M}\sum_i b_i
\]
by (5) applied to each positive deficit \(m_i(M-m_i)_+\). Also \(\sum_i m_i^3\ge nM^2-2Mq\sum_i b_i\), since for each small node \(m_i(M^2-m_i^2)\le2Mq b_i\). Therefore
\[
F_T(q)\le \frac{n^3}{6M}-\frac{nM}{6}
  +\left(\frac{nq}{2M}+\frac{q}{3}\right)\sum_i b_i. \tag{7}
\]
In particular at \(q=d/5\) the error is at most \(4n^2/(9d)\) by (6) and \(d<M\le n\). Every graph cut is even when \(d\) is even; thus the reciprocal small-cut part in (3) is bounded by \(\beta_d F_T(q)\).

## 3. Uniform control of the remaining reciprocal weights

Fix any path of \(T\). Orient its successive cuts by the shores containing the first endpoint; these shores are strictly nested and have distinct integer sizes \(x_e\). For two nested shores of sizes \(x<y\), put \(t=y-x\) and take their difference set. Its boundary is at most the sum of the two cut sizes, and at least \(t(M-t)\) by simplicity and regularity. Consequently among selected sizes with \(c_e\le u\) in one half-open coordinate bin of length \(M/2\), the largest minus the smallest is at most \(4u/M\). There are at most \(1+4u/M\) such sizes in each bin and at most \(3n/M\) bins. Counting the path separately for each unordered pair of original vertices yields
\[
F_T(u)\le n^3\left(\frac{3}{2M}+\frac{6u}{M^2}\right)\qquad (u>0).
\tag{8}
\]
For \(0<q\le M^2\), layer cake, using (4) for the tail starting at \(M^2\), gives
\[
\sum_{e:c_e>q}\frac{w_e}{c_e}
 \le \frac{n^3}{6M^2}+\int_q^{M^2}\frac{F_T(u)}{u^2}\,du
 \le n^3\left(\frac1{6M^2}+\frac3{2Mq}
                      +\frac6{M^2}\log\frac{M^2}{q}\right).
\tag{9}
\]
For the first inequality, each \(q<c_e\le M^2\) has coefficient \(1/M^2+\int_{c_e}^{M^2}u^{-2}\,du\); larger \(c_e\) have coefficient at most \(1/M^2\). The integral counts only additional nonnegative terms when it uses all of \(F_T(u)\). Putting \(q=d/5\) in (7) and (9), followed by multiplication by \(d/n\), proves (2) and its uniform explicit error.

## 4. The discrete dense bound and the combined upper theorem

Instead choose \(q=dM/(5n)\). This is at most \(d/5\), and (6) gives \(q b_i<d\) for every quotient node, so (5) now implies that **all** its masses are at least \(M\). There are therefore \(j\le k\) nodes. The weighted Wiener sum is at most \(H_j(n,M)\). To see this, for any fixed positive node weights a maximizing tree is a path. If it branches at \(v\), remove one whole branch at \(v\), but keep two others with endpoints \(a,b\) so \(v\) is strictly between them. The weighted sum of distances from a variable attachment point to the remaining tree is convex along \([a,b]\), and is strictly below the chord at \(v\) because the remaining vertex \(v\) has positive mass. Moving the detached branch to one of \(a,b\) therefore strictly increases its cross-distance sum and changes no other pair distances. This contradicts extremality. On the resulting path, its \(j-1\) ordered cut sizes \(x_i\) are separated by at least \(M\). Thus
\[
\sum_{i=1}^{j-1}(x_i-n/2)^2
 \ge \frac1{j-1}\sum_{i<\ell}(x_i-x_\ell)^2
 \ge \frac{M^2 j(j-1)(j-2)}{12}
\]
when \(j\ge2\), with the singleton case immediate. Subtracting from \((j-1)n^2/4\) proves the bound. Also \(H_{j+1}-H_j=(n^2-M^2j(j-1))/4>0\) for \(j<k\).

If \(d\) is even, all selected edges have even cuts. If \(d\) is odd, \(r=0\), and \(j=k\), every quotient node has the same even order \(M\); every selected cut then has even shore size and hence even cut size, since \(c_e\equiv d s_e\pmod2\). In the alternative \(j<k\) the upper bound is \(H_{k-1}\) irrespective of parity. These observations (including \(k=1\)) give \(\sum_{e:c_e\le q}w_e/c_e\le Z(n,d)\).

If \(n\le d^{4/3}\), the choice \(q=dM/(5n)\) in (9) gives error \(O(n^2d^{-2/3})\) in \(K(G)\). Indeed the middle term after multiplication by \(d/n\) is at most \(3n^2/(2q)\), and \(q\ge d^{2/3}/5\); the other terms are \(O(n^2\log d/d)\).

If \(n> d^{4/3}\), use the smooth upper bound (2). Its difference from \((d/n)Z(n,d)\) is \(O(M^2+n^2\log d/d)\). For the deterministic comparison put \(L=n/M=j+a\); take \(j=k\) in the usual cases and \(j=k-1\) in the odd exact-multiple case. Then \(0\le a\le1\) and
\[
\frac{1}{M^2}\left(\frac{n^3}{6M}-\frac{nM}{6}-H_j\right)
 =\Big(\frac j2-\frac16\Big)a+
  \Big(\frac j4+\frac14\Big)a^2+\frac{a^3}{6}.
\]
This is \(O(n/M)\) before multiplying by \(M^2\), so the claimed error follows after \(d/n\). Here \(M^2=O(n^2d^{-2/3})\) and \(\log d/d=O(d^{-2/3})\). The sparse argument applies for all sufficiently large \(d\), so its possible \(k=1\) bounded-\(d\) remainder can be absorbed in the absolute constant using (7) and (9). This proves the upper half of (1).

## 5. All admissible lower constructions, and prior

For \(k=1\) the desired lower bound is automatic (a connected \(d\)-regular circulant exists because \(n\ge d+1\) and \(nd\) is even, using paired steps and an antipodal matching for odd \(d\)). When forming a chain of \(j\ge2\) blocks, choose the \(j-2\) middle blocks of order \(M\) and split \(n-(j-2)M\) between the two caps as evenly as the needed parity permits. Each bridge bundle is disjoint from all other bundles. By Thomson's principle, a unit current crossing \(\ell\) such cuts of bundle size \(b\) has energy at least \(\ell/b\), since the flows across each distinct bundle have net one. Thus \(S(G)\) is at least \(1/b\) times the weighted Wiener sum of the chain.

For even \(d\) use bundles of size two and \(j=k\). A middle block is \(K_M\) minus two disjoint edges, one pair of ports on each side. A cap of either integer size \(m\ge M\) is the \(d\)-regular circulant with steps \(\pm1,\ldots,\pm d/2\) minus one step-two edge, leaving its endpoints as ports. The cycles of step one keep the caps connected. Two matching edges between the ports of successive blocks restore regularity. For odd \(d\), \(r=0\), the same size-two construction with \(j=k\) uses equal block orders \(M\), so the caps can just be \(K_M\) minus one edge.

For odd \(d\) and \(r>0\), parity forces \(r\) to be even, so \(r\ge2\). Use single bridges and \(j=k\): a middle block is \(K_M\) minus one edge. Choose the excess orders of the two caps odd and positive, summing to \(r\) and differing by at most two. A cap of odd order \(m\ge M+1\) is obtained from the degree \(d-1\) circulant with steps \(\pm1,\ldots,\pm(d-1)/2\) by adding a near-perfect matching along the cycle of step \((m-1)/2\), leaving the selected portal unmatched. That cycle is Hamiltonian by coprimality and disjoint from the smaller steps. Endpoint degrees are \(d\) except the portal of degree \(d-1\). This same construction with \(j=k-1\ge2\) works in the odd \(r=0\) case, since the total excess over \(jM\) is then the even integer \(M\). If \(k-1=1\), the alternative \(H_1=0\) requires no construction.

In each case the cut sizes are \(x_i=iM+(n-jM)/2+e\) for \(1\le i<j\), with a common rounding shift \(|e|\le1\). Hence the weighted sum is exactly \(H_j-(j-1)e^2\), and multiplication by \(d/(bn)\) costs at most one. Taking the better chain proves the lower half of (1). When \(n/d\to\infty\), this also gives the sharp parity-separated limits in (2).

The necklace is classical, already motivating the 6.14 conjecture. [Kim–Madras–Chan–Kempton–Kirkland–Knudson, §5.1.1](https://arxiv.org/abs/2309.05171) study arbitrary-degree odd regular necklaces with the same cap degree sequences and derive order-\(n^2\) lower bounds, alongside \(K\le 3n^2\) for arbitrary regular graphs in §5.1. The novelty here is the matching **universal leading upper bound** and exact degree/order and parity dependence, not the underlying necklace lower construction. [Abdi–Ghorbani](https://arxiv.org/abs/2609.26699) concern the relaxation time rather than the inverse trace. A targeted search for growing-degree or dense regular extremizers of the Kirchhoff index and Aldous–Fill \(\tau_0\) did not locate the matching theorem. The fixed-degree cubic and quartic results use separate arguments.
