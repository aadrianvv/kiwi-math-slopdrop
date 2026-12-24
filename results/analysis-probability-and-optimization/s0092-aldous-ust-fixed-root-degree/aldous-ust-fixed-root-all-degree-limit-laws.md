# All fixed-root uniform-spanning-tree degree limits on high-degree regular graphs

Research companion, 19 Dec 2026. This is the same package as [Aldous's 1990 Conjecture 13](https://www.cs.cmu.edu/~15859n/RelatedWork/AldousRandomTrees.pdf#page=15) and its finite-order proof. Graphs are finite, connected, simple and unweighted; \(v_r\) is any specified vertex of an \(r\)-regular graph. The variable is \(D_r=\deg_{T_r}(v_r)-1\), where \(T_r\) is its uniform spanning tree.

**Theorem.** The complete list of proper weak limits of \(D_r\) as \(r\to\infty\) is
\[
 P_\lambda+\sum_{j\ge1}B_j,\qquad
 \lambda\in[1,\infty),\quad B_j\sim{\rm Bernoulli}(p_j),\quad
 0<p_j\le1,\quad \sum_j p_j<\infty.
 \tag{1}
\]
All summands are independent, \(P_\lambda\sim{\rm Poisson}(\lambda)\), and a finite or empty Bernoulli list is allowed. Each listed law is realizable by taking graphs for all sufficiently large integer degrees \(r\); there is no restriction on the lengths of that sequence other than \(r\to\infty\). This classifies a single degree, not the entire rooted local tree or limits at a uniformly random root.

## 1. Necessity and why the Poisson component cannot be smaller than one

Write \(A=N_G(v_r)\). By the exact weighted matrix-tree formula in the finite-order companion, \(D_r\) is a sum of \(r-1\) independent Bernoulli variables with \(p_{r,i}=(1+\nu_{r,i})^{-1}\), where \(\nu_{r,i}\) are the eigenvalues of the Laplacian of \(G-v_r\) traced to \(A\), after removing one zero. The same trace estimate gives
\[
  \sum_{i=1}^{r-1}p_{r,i}^{-1}
  \le (r-1)+r(r-1)=r^2-1 .
  \tag{2}
\]
Tightness of \(D_r\) implies bounded means \(M_r=\sum_i p_{r,i}\), since \(\operatorname{Var}D_r\le M_r\) and a subsequence \(M_r\to\infty\) would escape in probability. Rearrange each vector \(p_{r,i}\) in decreasing order, pad by zeros when taking coordinatewise limits, and pass to a subsequence with \(M_r\to M\) and \(p_{r,i}\to p_i\) for each fixed \(i\). Then \(\sum_i p_i\le M\). By Cauchy–Schwarz and (2), for fixed \(K<r-1\),
\[
 \sum_{i>K}p_{r,i}\ge\frac{(r-1-K)^2}{r^2-1}.
\]
It follows that \(\lambda:=M-\sum_i p_i\ge1\). This uses a bound on the reciprocal sum, not just the lower bound on the total mean; the latter would allow the wrong Poisson parameter.

For fixed \(z\in(0,1)\), expand the logarithm of \(\prod_{i>K}(1-(1-z)p_{r,i})\). Its difference from \(-(1-z)\sum_{i>K}p_{r,i}\) is \(O(\sum_{i>K}p_{r,i}^2)=O(1/K)\) uniformly in \(r\) for large \(K\), by sorting and bounded means. First pass \(r\to\infty\) on the first \(K\) terms and then \(K\to\infty\). The limit pgf is \(e^{(z-1)\lambda}\prod_i(1+(z-1)p_i)\); deleting zeros from the list gives (1). The independent sum exists because \(\sum_i p_i<\infty\). The distribution of any proper full weak limit is unchanged by the extracted subsequence.

## 2. A core star with the prescribed trace spectrum

Fix \(\lambda\ge1\) and a finite list \(p_1,\ldots,p_k>0\). Set \(\gamma_i=p_i^{-1}-1\). For all large \(r\), take a core graph with root \(v\) adjacent to \(r\) distinct boundary vertices \(A\). Partition \(A\) into one main block of size \(m=r-ks\) and \(k\) satellite blocks each of size \(s=\lfloor\sqrt r\rfloor\). For satellite \(i\), give it \(\lfloor r/2\rfloor\) dedicated auxiliary vertices with all edges from that satellite to each of those auxiliaries, no other initial incident edges at the auxiliaries. They are not adjacent to \(v\).

On the main block use a simple regular graph with degree \(m/\lambda+o(r)\) and all nonconstant adjacency eigenvalues \(o(r)\). For \(\lambda=1\) take the clique. For \(\lambda>1\), on \(\mathbb Z/m\) choose each inverse pair of nonzero generators independently with probability \(1/\lambda\), omitting the element of order two if present. The eigenvalues are real sums of independent bounded terms \(2\cos(2\pi jh/m)\) times these Bernoulli choices. For \(h=0\) the expected degree is \(m/\lambda+O(1)\); for \(h\ne0\) the expected eigenvalue is \(O(1)\), by summing the full finite Fourier series and accounting for at most two omissions. Hoeffding plus a union bound over \(m\) frequencies gives an outcome with all deviations \(O(\sqrt{m\log m})\).

Now place \(b_i=\lfloor\gamma_i s\rfloor\) edges from the \(i\)-th satellite to the main block, with bounded multiplicity of edge incidences at each satellite vertex (at most \(\lceil\gamma_i\rceil+1\)) and with distinct main endpoints across all these edges. This is possible since \(\sum_i b_i=O(s)=o(m)\). There are no parallel edges. Every core degree is at most \(r\) for large \(r\): the main vertices each gained at most one external port beyond their root edge, and when \(\lambda=1\) and \(k>0\), \(m\le r-1\) leaves this room. The case \(\lambda=1,k=0\) is already a clique. The root has degree \(r\) and the core is connected.

In the core with \(v\) deleted, tracing out an auxiliary vertex replaces its star on \(s\) vertices by the quadratic form \(\sum_{a=1}^s x_a^2 -(\sum_a x_a)^2/s\), simply by minimizing its potential. Thus with cross edges omitted the trace Laplacian \(L_0\) is the main Laplacian plus the satellite operators \(\lfloor r/2\rfloor(I-{\bf1}{\bf1}^{\mathsf T}/s)\). Its nullspace \(U\) is the \((k+1)\)-dimensional span of normalized block constants; \(L_0\) on \(U^\perp\) has all eigenvalues at least \(c_\lambda r\) for large \(r\). The Laplacian \(C\) of the cross edges has norm \(O(1)\) since their maximum incidence degree is bounded. Its compression to \(U\) has satellite diagonal entries \(b_i/s\), main diagonal \(\sum_i b_i/m\), main/satellite entries \(-b_i/\sqrt{ms}\), and no intersatellite entries. It converges in that basis to \(\operatorname{diag}(0,\gamma_1,\ldots,\gamma_k)\).

## 3. Complete to a simple unweighted regular graph without disturbing the trace

When \(r\) is odd, fill each missing degree stub of each core vertex except \(v\) with its own private graph connected by one edge: on \(r+2\) new vertices, start with the clique, designate a port, remove two edges from the port to distinct vertices, then remove a perfect matching on the remaining \(r-1\) vertices. The port has degree \(r-1\), all other vertices have degree \(r\); connect the port to the core stub. This is simple and the gadget is connected for large \(r\). Every such decoration can be assigned a common potential equal to that at its attachment vertex, so it leaves the trace exactly unchanged.

When \(r\) is even, first pair the odd-degree core vertices (there are evenly many, and \(v\) is not one). Join each pair by its own internally disjoint unit-edge path of length \(r^4\) through new vertices. Original degrees are now even and at most \(r\), and path vertices have degree 2. For every current vertex \(x\) with missing degree \(q=r-\deg(x)>0\) (necessarily even), take a fresh clique on \(r+1\) vertices, delete a matching of size \(q/2\), and attach \(x\) to each of the \(q\) endpoints of the deleted matching. Every introduced vertex now has degree \(r\), as does \(x\). Again these private one-vertex attachments have no trace effect.

After tracing out the new path vertices, the only effect of the even-degree completion in \(G-v\) is to add conductance \(r^{-4}\) between each paired pair of original vertices. Tracing to \(A\) afterwards increases the original trace form, since one minimizes the old energy plus nonnegative new energy over the original auxiliaries. For an upper bound, test the harmonic extension for the original core. Every extended potential is within the range of the boundary values, since each auxiliary is assigned its own satellite average. The increase is at most \(4r^{-4}(\#\text{pairs})\|x_A\|_2^2\), and \(\#\text{pairs}=O(r)\) for fixed \(k\). Thus the trace on \(A\) in the final regular graph is \(S=L_0+C+E\) with \(E\succeq0\), \(\|E\|=o(1)\) (and \(E=0\) in the odd construction). All completions are connected and simple; none changes the neighbors or degree of \(v\).

## 4. Extract the low Bernoulli parameters and the Poisson bulk

The first \(k+1\) eigenvalues of \(S\) differ by \(O(1/r)\) from those of its compression to \(U\). To see this, test \(U\) for the upper bounds by min–max. For the lower bounds, write a vector as \(u+w\) on \(U\oplus U^\perp\). The off-block operator has bounded norm; absorb its cross term at the expense of \(O(r^{-1})\|u\|^2+(c_\lambda r/4)\|w\|^2\). The remaining high block is bounded below by \(c_\lambda r/2\) for large \(r\), and the compression on \(U\) has bounded norm. Comparing with this diagonal form gives all \(k+1\) lower bounds. The low eigenvalues therefore converge as a multiset to \(0,\gamma_1,\ldots,\gamma_k\). One zero is exact by the Laplacian identity. Removing it in the tree-degree formula leaves precisely the desired limiting Bernoulli list, even if some \(\gamma_i=0\).

By the bounded perturbation eigenvalue inequality, the remaining eigenvalues can be matched, in sorted order, within \(O(1)\) of the high eigenvalues of \(L_0\). In this multiset \(m-1\) values are \(r/\lambda+o(r)\) uniformly, and \(k(s-1)=o(r)\) values equal \(\lfloor r/2\rfloor\). All are of order \(r\). Their Bernoulli probabilities have maximum \(O(1/r)\) and sum tending to \(\lambda\). Their sum converges to \({\rm Poisson}(\lambda)\) by the law of small numbers. The generating polynomial factorization says these terms are independent of the finitely many low ones, so the complete limit is (1) with the fixed finite list.

For an infinite summable list, the laws with the first \(k\) Bernoulli variables converge in total variation to the full one, by coupling (error at most \(\sum_{j>k}p_j\)). For each \(k\), weak convergence of the corresponding discrete variables on \(\mathbb Z_{\ge0}\) also gives convergence in total variation: sum the mass differences first on a fixed finite set carrying almost all limit mass. Choose increasing degree thresholds beyond which this error for list \(k\) is at most \(1/k\). Use list \(k\) between thresholds \(k\) and \(k+1\). This gives realizability for all large degrees, not merely a subsequence.

**Corollary.** For a sequence of deterministic vertices of regular graphs with degrees going to infinity, \(D_r\Rightarrow{\rm Poisson}(1)\) if and only if \(\mathbb E D_r\to1\). Necessity follows from tightness, bounded means and the uniform exponential-moment bound \(\mathbb E e^{tD_r}\le\exp(M_r(e^t-1))\), \(t>0\). For sufficiency, stochastically couple with the lower binomial from the finite theorem. Their nonnegative integer difference is nonzero with probability at most its expectation, which tends to zero.

**Prior scope.** The determinant law for UST edge indicators is [Burton–Pemantle (1993)](https://arxiv.org/abs/math/0404048); their §5 treats the related but different Conjecture 11 and informative Poisson conditions. The Poisson-plus-Bernoulli closure argument is standard triangular-array probability; the additional restrictions and converse above concern regular simple graph realizability at specified roots. Neither the [dense graphon local limit](https://arxiv.org/abs/1711.09788) nor the [high-degree regular local limit](https://arxiv.org/abs/2011.08833) has this scope: both concern typical roots (with dense minimum degree for the former). The target is not an all-roots Poisson assertion, and no new claim about Conjecture 11 is needed.
