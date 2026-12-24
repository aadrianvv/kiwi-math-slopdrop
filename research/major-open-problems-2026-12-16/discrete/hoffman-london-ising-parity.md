# Even/odd spanning-forest components and the two-state antiferromagnetic tree minimum

Research manuscript, 17 December 2026. Independent proof audit passed; literature priority remains provisional. A scoped answer to [Csikvári–Lin (2014), Problem 7.2 in the arXiv version, cited as Problem 6.2 by Galvin et al.](https://arxiv.org/abs/1307.6721), and the complete-multipartite subquestion [Galvin–Marmorino–McMillon–Nir–Redlich, Problem 6.4](https://arxiv.org/html/2512.23828v1#S6). Not a classification of all Hoffman–London graphs or all multipartite graphs.

## 1. A coefficientwise parity comparison

For a tree \(T\), define
\[
 \Phi_T(t,y)=\sum_{F\subseteq E(T)}t^{|F|}y^{o(F)},
\]
where \(F\) denotes the spanning forest (including isolated vertices) and \(o(F)\) is its number of odd-order components.

**Parity theorem.** Any nontrivial generalized tree shift in the sense of Csikvári (also called a KC move) satisfies
\[
 \Phi_{T^{KC}}(t,y)-\Phi_T(t,y)=(y^2-1)\,\Psi(t,y)
 \quad\text{for some }0\ne\Psi\in\mathbb Z_{\ge0}[t,y].
\]
In fact \(\Psi(t,y)>0\) for \(t>0,y>0\). Thus among trees on \(n\) vertices, the path minimizes \(\Phi_T(t,y)\) when \(t\ge0,y\ge1\), and is unique if \(t>0,y>1\). The star is the maximum under these conditions. Equivalently, for a uniformly sampled spanning subforest with prescribed number of edges, the number of odd components in the path is stochastically no larger than in any tree; the star is the other extremum. This last assertion follows by taking the coefficient of \(t^k\): each monomial \(y^j\) in the nonnegative quotient transports mass from odd count \(j\) to \(j+2\), and gives a nonnegative difference for every threshold tail. The total number of edge subsets with \(k\) edges is common.

A KC move takes two non-leaf endpoints of a bare path, with rooted attachments \(L,R\) at its two ends, and reattaches all of \(R\) to the left endpoint while retaining the whole bare path. The path and star are the least and greatest elements of this ordering; see [Csikvári, *On a poset of trees*, §2](https://csikvarip.web.elte.hu/csikvarin2002uj.pdf#page=3) and the formulation/relation in [Galvin et al., §3](https://arxiv.org/html/2512.23828v1#S3).

For a rooted attachment \(L\), let \(L_a\) for \(a=0,1\) be its edge-subset polynomial weighted by \(t\) per retained edge and \(y\) per odd component **other than its root component**; restrict the root component to have \(a\) additional vertices modulo 2 after excluding the root. Define \(R_b\) identically. The roots are already counted in the connector path, so these variables do not double count vertices even after reattachment. Both polynomials have nonnegative coefficients. For a nontrivial attachment the polynomial of extra parity 1 is nonzero, witnessed by retaining just one root-incident edge.

Let \(g(j)=1\) for even \(j\), \(g(j)=y\) for odd \(j\). Consider a subset of retained connector-path edges. If both endpoints lie in the same component, its vertex set contains the whole connector path and receives both attachments before or after, hence no change. Otherwise let \(p,q\) be the orders of its left and right endpoint components and let \(\mathbf m\) be the ordered list of middle-component orders. Apart from the common weights of retained connector edges and intermediate components, the KC difference with fixed parity labels \(a,b\) is
\[
 L_aR_b\bigl[g(p+a+b)g(q)-g(p+a)g(q+b)\bigr].
\]
The case \(b=0\) vanishes. The terms \(a=0,b=1\) sum to zero by reversing the connector path subsets, which exchanges \(p,q\) and preserves the weights of the middle components. The remaining \(a=b=1\) term is \(L_1R_1\) times \(y^2-1\) for two odd endpoint components, its negative for two even endpoint components, and zero otherwise.

To compare the two remaining path sums, identify a path forest with the ordered composition \((p,\mathbf m,q)\) of the number of connector vertices. Inject a composition with even \(p,q\) into odd endpoints by
\[
 (p,\mathbf m,q)\longmapsto(p-1,\mathbf m,q+1).
\]
It preserves the count of components and hence the number of retained path edges, as well as all middle-component weights. It is well-defined and injective since an even endpoint order is at least 2. Its right endpoint has order at least 3. There is an unmatched odd-odd composition with right order 1: take no middle component when the connector length in vertices is even, and a single middle singleton when it is odd. This includes the two-vertex and three-vertex cases. Therefore the residual odd-odd weight is a nonzero polynomial with nonnegative coefficients. Multiplying it by \(L_1R_1\) proves the stated factor and strictness for positive \(t,y\). For any pair related by a chain of shifts add the quotients, so the extremal and stochastic assertions follow.

## 2. The Ising corollary

Let a homogeneous two-state weighted model have positive vertex weights \(A,B\), equal same-state interaction \(\theta\ge0\), and opposite-state interaction \(\beta\ge\theta\). Then \(Z_T\ge Z_{P_n}\) for all \(n\)-vertex trees; if \(\beta>\theta>0\) and \(A\ne B\), equality holds only for the path. This includes arbitrary antiferromagnetic strength and arbitrary homogeneous external field.

Indeed for \(\theta>0\) expand the interaction matrix as
\[
 \begin{pmatrix}\theta&\beta\\\beta&\theta\end{pmatrix}
  =\theta(J+xE),\qquad x=\beta/\theta-1\ge0,\quad
 E=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]
An edge set \(F\) of \(E\)-terms forces opposite states along its components. A component of size \(m\) with bipartition \(r,m-r\) has total vertex weight \(A^rB^{m-r}+A^{m-r}B^r\), which is at least
\[
 2(AB)^{m/2} y^{\,m\bmod2},\qquad y=\frac{A+B}{2\sqrt{AB}}\ge1,
\]
by minimizing the absolute bipartition imbalance; equality holds for all path components. The number of spanning-forest components is \(n-|F|\). Hence
\[
 Z_T\ \ge\ \theta^{n-1}(2\sqrt{AB})^n\,\Phi_T(x/2,y)
 \ \ge\ \theta^{n-1}(2\sqrt{AB})^n\,\Phi_{P_n}(x/2,y)=Z_{P_n}.
\]
If \(x>0,y>1\), the second inequality is strict off the path. If \(\theta=0,\beta>0\), only the two proper bipartite state assignments remain and the path directly minimizes by balanced bipartition; all-zero interaction is trivial. The equality case \(A=B\) or \(\theta=\beta\) gives a tree-independent partition function. Ferromagnetic equal-diagonal models satisfy the increasing-columns proof already in Galvin et al.; that regime is not claimed new here.

## 3. Actual complete multipartite targets beyond the previous criterion

Let \(H\) have \(k\) parts of size \(a\) and \(k\) parts of size \(b\), \(k\ge2\) and \(a,b\ge1\). For a homomorphism of a tree, first assign each domain vertex its macrotype (which of the two groups of parts carries its image). Each same-type induced component is a tree, so assigning its vertices actual part labels has \(k(k-1)^{m-1}\) choices on a component of size \(m\). Then choose the image in each target part independently. Therefore the total is exactly the two-state partition function of §2, with \(A=ka,B=kb,\beta=1,\theta=(k-1)/k\). It follows that \(H\) is Hoffman–London, strongly so when \(a\ne b\). This only addresses the equal group multiplicities subfamily of Problem 6.4. The case \(k=1\) is the already-known complete bipartite example.

This is not automatic from the previous increasing-columns sufficient condition. For example \(K_{4,4,1,1}\) has class vertex counts 8 and 2, and transfer matrix \(M=\left(\begin{smallmatrix}4&2\\8&1\end{smallmatrix}\right)\), with row sums 6 and 9 forcing that order, but the terminal column decreases \(2\to1\). In fact ordinary homomorphism counts themselves **can decrease under a single KC move** even in this class. Let the bare connector have one edge. The rooted attachment \(L\) is one edge giving conditional message \((6,9)\), and \(R\) is the four-leaf star seen from one extra leaf attached to its center, giving \(M(6^4,9^4)^\top=(18306,16929)^\top\). Formula (7) of [Galvin et al., §3](https://arxiv.org/html/2512.23828v1#S3) gives its change as \(16(9-6)(16929-18306)=-66096\). The proof applies the KC order to the parity lower bound instead, exactly saturated by the path.

Priority: [Galvin et al., Problem 6.4](https://arxiv.org/html/2512.23828v1#S6) leaves the unrestricted complete multipartite formulation open; their Theorem 2.6 covers two actual parts, and their increasing-column theorem does not subsume the example above. Targeted searches did not locate the parity-cluster or homogeneous equal-diagonal antiferromagnetic comparison; exact priority remains provisional. Unequal groups of part multiplicities give unequal diagonal interactions and are not covered. General \(q\)-state weighted coloring and general Hoffman–London classification remain open.
