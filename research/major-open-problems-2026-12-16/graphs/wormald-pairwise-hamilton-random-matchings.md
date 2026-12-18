# Wormald's pairwise-Hamilton probability for random perfect matchings

Let \(M_1,\ldots,M_r\) be independent uniform perfect matchings on \([2n]\). Count a common edge of two matchings as a two-edge cycle with the two colors distinguished. Write
\[
p_n=\mathbb P(M_1\cup M_2\text{ is Hamilton})
=\frac{D_n}{N_n},\qquad
D_n=2^{n-1}(n-1)!,\quad N_n=(2n-1)!!.
\]
In particular \(p_n\sim\sqrt{\pi}/(2\sqrt n)\).

**Theorem.** For every fixed finite simple graph \(H\) on \([r]\), with \(h=|E(H)|\), one has
\[
\boxed{\quad
\mathbb P(M_i\cup M_j\text{ is Hamilton for every }ij\in E(H))
 = p_n^{h}\bigl(1+O_H(n^{-1})\bigr).
\quad}
\tag{1}
\]
Taking \(H=K_r\) answers [Nicholas Wormald's BCC17.6 / DM348, printed p.42](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=42), posed at the 17th British Combinatorial Conference in 1999. In fact the ratio in (1) has an asymptotic expansion to every fixed order in integer powers of \(1/n\), with rational coefficients obtainable by finite cycle-pattern enumeration.

**Prior and exact scope.** [Kim–Wormald, *Random Matchings Which Induce Hamilton Cycles and Hamiltonian Decompositions of Random Regular Graphs*, JCTB 81 (2001), author preprint §1.3, Corollary 3](https://users.monash.edu/~nwormald/papers/hhpre.pdf#page=5) gives the same leading constant when the constraint graph is 2-degenerate (and uniform error for appropriate growing orders in that class). This covers the triangle but not the first new complete case \(K_4\). [Glock–Sgueglia, *On Kotzig's conjecture in random graphs*, arXiv:2510.01949, Theorem 1.4 and §8](https://arxiv.org/abs/2510.01949) give the correct order uniformly for a *single* fresh matching against any fixed edge-disjoint tuple of prescribed matchings, and ask for the leading constant in that stronger pointwise model. We determine the leading constant in Wormald's independent uniform model, not for all prescribed configurations. Nor do we claim a perfect 1-factorisation of a uniform random regular graph (a different Wormald conjecture), or a result with \(r\) growing with \(n\). The latter distinction includes the separate [Glock–Lichev–Sgueglia hitting-time theorem](https://arxiv.org/abs/2611.02128) for the binomial random graph process. Focused searches did not locate an earlier all-fixed-constraint-graph equivalent.

## 1. Joint moments of the short alternating cycles

Let \(X_{ij,s}\) count components of length \(2s\) in \(M_i\cup M_j\). For any fixed bound on \(s\), the joint factorial moments of all these variables, over all distinct pairs \(i<j\), equal those of independent Poisson variables of means \(1/(2s)\), up to \(O(n^{-1})\) for each fixed multi-index. The assertion concerns **all** pairs jointly, including pairs sharing a matching color.

For the proof expand any joint factorial moment as a sum over ordered lists of distinct colored cycle occurrences within each designated \((i,j,s)\). For vertex-disjoint cycles of respective lengths \(2s_1,\ldots,2s_k\), the number of assignments is
\[
\frac{(2n)_{\underline{2\sum_a s_a}}}{\prod_a (2s_a)}.
\]
For each cycle, choose a starting vertex and orient the traversal so that the first edge has the smaller of its two colors. This counts each fixed colored cycle \(2s_a\) times, also for the double edge \(s_a=1\). The disjoint lists have \(2\sum_a s_a\) distinct colored edges. For any color with \(b\) prescribed disjoint edges, its probability of supplying these edges is \(\prod_{\ell=0}^{b-1}(2n-2\ell-1)^{-1}\); multiply over colors. The disjoint contribution is therefore \(\prod_a(2s_a)^{-1}(1+O(n^{-1}))\).

For a list with overlaps, inconsistent incidences (two different edges of one color at a vertex) give zero. Otherwise form the multigraph union with each distinct colored edge counted only once. Every connected component has minimum degree at least two. Any component containing distinct overlapping cycles has more edges than vertices: if it had equally many, it would be connected and 2-regular, hence a single colored cycle, and an occurrence is specified uniquely by its colored edge set. Falling factorials exclude repetitions within a type, and different types cannot give that same colored edge set. Each of the finitely many abstract overlap patterns with \(v\) vertices and \(e\) edges thus contributes \(O(n^{v-e})=O(n^{-1})\), by the same prescribed-edge probability. This proves the assertion. The same finite-pattern count shows that each such factorial moment is **exactly a rational function of \(n\)** for sufficiently large \(n\), since every abstract identification pattern has a constant combinatorial weight times a falling factorial for its vertex injections and a rational prescribed-edge factor.

## 2. Harmonic cutoffs are polynomials in short cycles

Equip the set \(\Omega_n\) of perfect matchings with the uniform probability measure. Define the kernel
\[
K(m,m')=p_n^{-1}\mathbf 1_{\{m\cup m'\text{ Hamilton}\}},
\]
whose mean as a function of \(m'\) is \(1\) for each \(m\). Its integral operator is the ordinary Hamilton adjacency matrix divided by \(D_n\). The matching permutation module under \(S_{2n}\) is the multiplicity-free sum of \(S^{2\lambda}\) over partitions \(\lambda\vdash n\), where \(2\lambda=(2\lambda_1,2\lambda_2,\ldots)\); see [Bamberg–Klawuhn, §3.3](https://arxiv.org/pdf/2507.00813#page=5). Any simultaneous-relabeling-invariant kernel is consequently a scalar on each summand. By the full-cycle zonal eigenvalue formula (Diaconis–Lander, stated in [Lindzey, *Matchings and Representation Theory*, Corollary 2.3.5, printed p.19](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/9d33772f-c7dc-409f-a4ed-521da8d87890/content#page=31)), its scalar for our normalized operator is
\[
\frac{1}{D_n}
  \prod_{(i,j)\in\lambda\setminus\{(1,1)\}}(2j-i-1).
\tag{2}
\]
The scalar for the one-row partition \((n)\) is \(1\), which also checks the normalization. Formula (2) before division is the coefficient of \(x\) in the usual zonal content polynomial \(\prod_{(i,j)\in\lambda}(x+2j-i-1)\).

Fix a nonnegative integer \(L\), with \(n>2L\), and let \(K_{\le L}\) be the invariant operator obtained by retaining the scalar of \(K\) precisely at \(\lambda_1\ge n-L\). Its complement satisfies
\[
\|K-K_{\le L}\|_{2\to2}=O_L(n^{-L-1}).
\tag{3}
\]
To see this, a nontrivial nonvanishing product in (2) cannot contain the box \((3,2)\), so \(\lambda=(a,b,1^c)\) with \(a\ge b\ge1\), \(a+b+c=n\). Put \(d=n-a=b+c\). The absolute scalar is
\[
\frac{2^{a-1}(a-1)!\,(2b-3)!!\,(c+1)!}{2^{n-1}(n-1)!}
 \le \frac{2^{-c-1}}{\binom{n-1}{d}},
\]
using \((-1)!!=1\), \((2b-3)!!\le 2^{b-1}(b-1)!\), and \((b-1)!(c+1)!\le d!\). If \(d\ge L+1\) and \(a-1\ge L+1\), the binomial is at least \(\binom{n-1}{L+1}\). If \(a-1\le L\), then \(c\ge n-2(L+1)\), which gives the exponentially small bound instead.

Here is the key description of the cutoff. For a partition \(\mu\) of any integer at most \(L\), with \(u_s\) parts of size \(s\), put
\[
B_\mu(m,m')=\prod_{s=1}^L\binom{X_s(m,m')}{u_s},
\]
where \(X_s\) counts the two-color \(2s\)-cycles of the pair. Include \(B_\varnothing=1\). Then \(\{B_\mu:|\mu|\le L\}\) is a basis of the invariant kernels supported on the summands \(\lambda_1\ge n-L\).

Indeed \(B_\mu\) counts subcollections of alternating cycles, so it is a sum of kernels \(\mathbf 1_{\{P\subseteq m\}}\mathbf 1_{\{Q\subseteq m'\}}\) over pairs of partial matchings \(P,Q\) on the same \(2|\mu|\) vertices with union type \(\mu\). Their ranges lie in the span of partial matching indicators using at most \(L\) edges. For a partial matching \(P\) of \(j\) edges, its indicator is fixed by a subgroup \(S_{2n-2j}\) permuting the unused vertices. Its projection onto \(S^{2\lambda}\) is therefore fixed by that subgroup. By Young's branching rule, presence of an invariant vector on restriction to \(S_{2n-2j}\) requires that \(2\lambda\) contain the one-row diagram \((2n-2j)\): equivalently \(\lambda_1\ge n-j\). This proves the range condition. To prove independence, realize, for each vector \((x_s)_{1\le s\le L}\) with \(\sum_s s x_s\le L\), the pair union having those cycles and one cycle of half-length \(n-\sum_s s x_s>L\). Such pairs exist by constructing colored cycles on disjoint vertex sets. The array of evaluations \(\prod_s\binom{x_s}{u_s}\) is triangular in increasing total weight, since it vanishes unless \(u_s\le x_s\) for all \(s\), and has diagonal one. Finally the number of these basis candidates is \(\sum_{j=0}^L p(j)\), where \(p(j)\) counts partitions of \(j\). This equals the number of \(\lambda\vdash n\) with first row at least \(n-L\), by deleting that row, since \(n>2L\). The dimension statement follows by multiplicity freeness.

Consequently \(K_{\le L}\) is the ordinary Hilbert–Schmidt orthogonal projection of \(K\) on this polynomial span. Under the uniform normalization, the Hilbert–Schmidt inner product of kernels is \(\mathbb E_{m,m'}[K_1(m,m')\overline{K_2(m,m')}]\) for independent uniform \(m,m'\). Let \(G_n\) be the Gram matrix of the \(B_\mu\) for this inner product. By Section 1 it converges, with error \(O_L(1/n)\), to the Gram matrix of those binomial polynomials at independent Poisson variables of means \(1/(2s)\). This limit is positive definite: the Poisson law has full support on \(\mathbb N^L\), and the binomial polynomials are independent. Furthermore
\[
\mathbb E[K B_\mu]=\mathbf 1_{\{\mu=\varnothing\}},
\]
since a Hamilton pair has no short cycles. Therefore the coefficient vector of \(K_{\le L}\) is \(G_n^{-1}\) applied to the \(\varnothing\)-coordinate unit vector. It is uniformly bounded for fixed \(L\); each coefficient is a rational function of \(n\) for sufficiently large \(n\) by Section 1. It follows from the same bounded moments of the cycle polynomials that
\[
\|K_{\le L}(M,M')\|_u=O_{L,u}(1)\quad(u<\infty\text{ fixed}),\qquad
\mathbb E K_{\le L}(M,M')=1 .
\tag{4}
\]
The exact mean follows by projection against the constant polynomial. No boundedness of this cutoff in pointwise supremum norm is needed.

## 3. Telescoping the edge constraints

For \(h\ge1\), the probability in (1) divided by \(p_n^h\) is the expectation of the product of \(K(M_i,M_j)\) over \(ij\in E(H)\). Replace its kernels one edge at a time by \(K_{\le L}\) with \(L=h\). In a single replacement at \(ij\), condition on the matchings \(Z=(M_\ell:\ell\notin\{i,j\})\). Denote the product of all factors not incident to \(i,j\) by \(A(Z)\), and the remaining products at \(i\), \(j\) by \(F_Z(M_i)\), \(G_Z(M_j)\). Every edge of \(H\) occurs once, so the factor being replaced is the only factor involving both \(M_i\) and \(M_j\). Using (3), the absolute replacement error is at most
\[
\|K-K_{\le L}\|_{2\to2}\,
 \mathbb E_Z\bigl[|A(Z)|\|F_Z\|_2\|G_Z\|_2\bigr].
\tag{5}
\]
By Cauchy–Schwarz in \(Z\), the expectation here is at most
\[
(\mathbb E_Z |A|^2)^{1/2}
\bigl(\mathbb E_{Z,M_i,M_j}|F_Z(M_i)|^2 |G_Z(M_j)|^2\bigr)^{1/2}.
\]
Apply Hölder separately to the factors of these two expressions. The marginal argument of every factor is an independent uniform pair, whether or not different factors share variables. By (4) each cutoff factor has bounded fixed-order norms, and each unreplaced \(K\) has every fixed-order norm at most \(p_n^{-1}=O(\sqrt n)\). Thus the expectation in (5) is \(O_{H,L}(n^{(h-1)/2})\). Combined with (3) this bounds the entire telescoping error by \(O_H(n^{-1})\) (and any desired inverse power by increasing fixed \(L\)). The case of no edges is exact.

For the cutoff-only product use the joint factorial moments of Section 1, expanding finitely many binomial polynomials with bounded coefficients. Its expectation differs by \(O_{H,L}(1/n)\) from the expectation obtained by using independent copies of the Poisson vector \((X_s)_{1\le s\le L}\) for each edge. In that comparison product it factors. Each factor has Poisson expectation \(1+O_L(1/n)\), by its exact expectation \(1\) in (4) and single-pair moment comparison. Hence the normalized probability is \(1+O_H(1/n)\), proving (1).

For the all-orders assertion, for a requested order \(A\) use a fixed cutoff \(L>A+h\). The exact cutoff-only expectation is rational in \(n\): its coefficient vector and every fixed mixed factorial moment are rational, by Sections 1–2. This rational function has constant term \(1\) at \(1/n=0\) and differs from the normalized probability by \(o(n^{-A})\) by (5). Expanding it at zero gives the claimed rational coefficients; different sufficiently large cutoffs agree to the requested order by uniqueness of the expansion.

Finally, for a fixed graph of constraints on some first matchings, and a fixed subset of \(s\) of those matchings, condition the tuple on satisfying those constraints. Write \(Z_n\) for the conditional probability, given the tuple, that a fresh uniform matching is compatible with all \(s\) of the specified matchings. Applying (1) to the fixed constraint graph with one or two fresh independent vertices joined to these \(s\) positions gives \(\mathbb E[(Z_n/p_n^s)^j]=1+O(n^{-1})\) for \(j=1,2\) under that conditioning. Thus \(Z_n/p_n^s\to1\) in \(L^2\), a typical-instance version of the prescribed-tuple question, not its uniform version.
