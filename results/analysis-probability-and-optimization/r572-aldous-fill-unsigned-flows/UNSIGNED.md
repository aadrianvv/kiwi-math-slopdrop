# The exact limit of unsigned canonical-path certificates

Research manuscript. For a finite irreducible reversible Markov chain on \(n\ge2\) states, optimize the usual scalar canonical-path coefficient over **both** arbitrary splittable routings and arbitrary positive edge lengths. We give its exact dual: it maximizes the ratio of the stationary mean squared shortest-path distance to the quadratic edge-length budget. Equivalently it is the best unsigned operator-norm multicommodity certificate. The optimal coefficient can exceed the true relaxation time by \(\Theta(\log^2 n)\), and this is the sharp worst-case order.

This concerns the limits of the unsigned method, not a first solution of [Aldous–Fill Open Problem 3.44](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch3.S8.html). Their formulation asks for an exact infimum over flows without specifying a norm or a no-cancellation constraint; their [1994 §4.4](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S4.html) also permits similar constructs and gives the classical unsigned upper bound. If signed operator-norm certificates are allowed, the exact identity is already a special case of [Boman–Hendrickson 2003 support theory](https://doi.org/10.1137/S0895479801390637), and the simultaneous eigenvalue statement is part of [Boman–Guattery–Hendrickson 2007](https://doi.org/10.1137/050642174). The brief electrical argument in §1 is included to explain how that established algebraic identity uses actual positive probabilities on directed paths, with cancellation only in signed edge aggregation.

## Definitions and exact statements

Let \(G=(V,E)\) be the undirected graph of transitions of positive rate, omitting loops, with conductances \(c_{\{x,y\}}=\pi_xP(x,y)=\pi_yP(y,x)>0\) in discrete time, or \(c_{\{x,y\}}=\pi_xq(x,y)\) for a continuous-time generator. Write \(C=\operatorname{diag}(c_e)\). The Dirichlet energy is
\[
                    \mathcal E(f)=\sum_{e=\{x,y\}} c_e(f(x)-f(y))^2.
\]
The relaxation time \(\tau\) is the optimal constant in \(\mathrm{Var}_\pi(f)\le\tau\mathcal E(f)\). For a discrete-time chain this is \((1-\lambda_2(P))^{-1}\) for the second-largest eigenvalue in algebraic order, not the absolute-gap convention for nonlazy chains.

Index commodities by unordered distinct pairs \(j=\{x,y\}\), fix an orientation of each, and let \(d_j=\pi_x\pi_y\). A routing \(\theta\) chooses, separately for every \(j\), a probability distribution on the finite set of simple paths from its source to its sink. Write \(p_{ej}=\Pr_{\theta_j}(e\in\gamma)\), ignoring the direction of the traversal. For any assignment of positive lengths \(\ell_e\), set \(\ell(\gamma)=\sum_{e\in\gamma}\ell_e\) and define
\[
 K(\theta,\ell)=
   \max_{e\in E}\frac{1}{c_e\ell_e}
      \sum_j d_j\,\mathbb E_{\theta_j}
                  [1_{\{e\in\gamma\}}\ell(\gamma)].
\]
This is the usual weighted-path Cauchy–Schwarz certificate, so it upper bounds \(\tau\). The choices \(\ell_e=1/c_e\) and \(\ell_e=1\) give the classical resistance and unit-length versions. Let
\[
 \mathfrak P=\inf_{\theta,\ell>0}K(\theta,\ell),\qquad
 \mathfrak U=\inf_\theta
              \big\|C^{-1/2}(p_{ej}\sqrt{d_j})_{e,j}\big\|_{2\to2}^2.
\]
Then, with \(d_\ell(x,y)\) the shortest-path distance in \(G\) for edge lengths \(\ell\),
\[
  \boxed{\displaystyle
       \mathfrak P=\mathfrak U
          =\max_{\substack{\ell_e\ge0\\ \sum_e c_e\ell_e^2=1}}
                        \sum_{\{x,y\}}\pi_x\pi_y d_\ell(x,y)^2.} \tag{1}
\]
Zero edge lengths on the right are allowed (so a pseudometric can occur). They do not change the value of the supremum over positive lengths, by continuity. They are not needed in the primal weighted path coefficient, where the infimum over strictly positive lengths has the stated value. The routing distributions can vary without restrictions by pair; no common deterministic path rule, edge orientation, laziness or uniform stationary measure is assumed. All variational statements in §2 also hold verbatim with arbitrary nonnegative demands \(d_j\) in place of \(\pi_x\pi_y\); the relaxation comparison then refers to the corresponding quadratic demand energy.

## 1. Established signed counterpart

Fix arbitrary orientations of the graph edges and let \(D\) be the incidence matrix, mapping flows on these edges to vertex divergences. Let \(B\) have columns \(\sqrt{d_j}(e_x-e_y)\) in the commodity orientations. Then \(BB^\top=\operatorname{diag}(\pi)-\pi\pi^\top\). For any matrix of signed edge flows \(F\) with \(DF=B\),
\[
  \mathrm{Var}_\pi(f)=\|B^\top f\|_2^2
       \le\|C^{-1/2}F\|_{2\to2}^2\,\mathcal E(f).
\]
If \(L=DCD^\top\) is the conductance Laplacian and \(L^+\) its inverse on the sum-zero subspace, the simultaneous electrical choice \(F_*=CD^\top L^+ B\) is admissible. For any other \(F=F_*+G\), \(DG=0\), whence
\[
                F^\top C^{-1}F=B^\top L^+B+G^\top C^{-1}G. \tag{2}
\]
The first matrix is the Gram of the electrical routing and has nonzero eigenvalues equal to the reciprocal nonzero generator eigenvalues: the nonzero eigenvalues of \(B^\top L^+B\) equal those of \(L^{+1/2}BB^\top L^{+1/2}\), the variance-to-energy pencil on functions modulo constants. Thus the signed infimum is exactly \(\tau\) and the electrical choice simultaneously minimizes the Gram in Loewner order. Each electrical flow, made unit by dividing its column by \(\sqrt{d_j}\), decomposes into a probability mixture of simple paths by directing each nonzero edge along the potential drop. This directed flow is acyclic, so repeatedly extracting source-to-sink paths with their available flow yields the decomposition. In particular a common orientation for all commodities is not required, and allowing signed averaging does not require negative **path probabilities**.

## 2. Proof of the unsigned metric dual

For each simple path \(\gamma\) let \(v_\gamma=C^{-1/2}1_\gamma\), a nonnegative vector. Define two nonnegative symmetric matrices for a routing:
\[
 A(\theta)=\sum_j d_j\,\mathbb E_{\theta_j}(v_\gamma v_\gamma^\top),\qquad
 M(\theta)=\sum_j d_j\,(\mathbb E_{\theta_j}v_\gamma)
                                (\mathbb E_{\theta_j}v_\gamma)^\top .
\]
The matrix \(A\) accounts for the path before squaring its contribution, while \(M\) averages before taking an outer product. In particular \(\mathfrak U=\inf_\theta\lambda_{\max}(M(\theta))\).

For fixed \(\theta\), put \(u_e=\sqrt{c_e}\ell_e\). Direct substitution gives
\[
              K(\theta,\ell)=\max_e (A(\theta)u)_e/u_e.
\]
For every nonnegative symmetric \(A\), the infimum of this last ratio over strictly positive \(u\) equals \(\lambda_{\max}(A)\). One direction follows by multiplying \(Au\le ku\) by a nonnegative top eigenvector (its inner product with \(u>0\) is positive). For the other, apply Perron–Frobenius to \(A+\delta\mathbf1\mathbf1^\top\); its positive top eigenvector bounds the quotient for \(A\) by \(\lambda_{\max}(A+\delta\mathbf1\mathbf1^\top)\), and let \(\delta\downarrow0\). This also handles zeros or reducibility of \(A\). Thus \(\mathfrak P=\inf_\theta\lambda_{\max}(A(\theta))\).

The largest eigenvalue of either matrix is the maximum of its trace pairing with \(Q\succeq0\) of trace one. Both the routing space (a product of finite simplexes) and the trace-one PSD space are compact convex. For \(A\) the pairing is bilinear in \((\theta,Q)\). For \(M\) it is convex in \(\theta\) for fixed PSD \(Q\), because it is a sum of PSD quadratic forms in averaged vectors; it is linear in \(Q\) for fixed \(\theta\). Both pairings are continuous, so minimax swaps \(\inf_\theta\max_Q\) with \(\max_Q\inf_\theta\).

In either max–inf expression the maximizing matrix can be taken rank one with a nonnegative vector, **before** the inner minimization. For any PSD \(Q\), define \(u_e=\sqrt{Q_{ee}}\). Then \(u\ge0\), \(\|u\|_2=1\), and \(Q_{ef}\le|Q_{ef}|\le u_eu_f\). Because \(A(\theta),M(\theta)\) are entrywise nonnegative for **every** \(\theta\), replacing \(Q\) by \(uu^\top\) increases each trace pairing and also their infima. Conversely all such \(uu^\top\) are available. This pointwise domination is what permits the rank-one restriction although \(\inf_\theta\operatorname{tr}(QA(\theta))\) is generally not linear in \(Q\).

Set \(\ell_e=u_e/\sqrt{c_e}\). For the \(A\) pairing, the inner optimization minimizes \(\sum_j d_j\mathbb E_{\theta_j}(\ell(\gamma)^2)\); for \(M\) it minimizes \(\sum_j d_j(\mathbb E_{\theta_j}\ell(\gamma))^2\). The lengths are nonnegative and demands independent, so for either inner problem a shortest path in each commodity attains the minimum, irrespective of zeros or ties. The normalized edge-length budget is \(\sum_e c_e\ell_e^2=1\). Hence both optimizations give (1). This identifies the optimized traditional scalar method even when splitting across many equal-shortest paths is useful; it does not assert the strongest possible bound among all unsigned nonlinear certificates.

### Polynomial-sized routing formulation

Equation (1) also identifies the value of a polynomial-sized semidefinite program, despite the possible exponential family of simple paths. For each pair \(j\) with \(d_j>0\), take two nonnegative arc-flow variables per undirected edge and impose the linear constraints for one unit of divergence from its source to its sink. Write \(P_{ej}\) for the sum of its two arc flows, and \(D_{\mathrm{dem}}=\operatorname{diag}(d_j)\), omitting the zero-demand pairs. Minimize \(t\) subject to
\[
               \begin{pmatrix}
                   t C & P\\[1mm] P^\top &D_{\mathrm{dem}}^{-1}
                 \end{pmatrix}\succeq0 .
\]
Its Schur complement is exactly \(\|C^{-1/2}P D_{\mathrm{dem}}^{1/2}\|_{2\to2}^2\le t\). A path routing gives these arc variables. Conversely, cancel circuits of each arc flow and decompose it into simple directed unit routes; this only decreases \(P\) entrywise, and the norm of a nonnegative matrix is monotone under entrywise increase, as is seen by testing its norm on nonnegative input vectors. Thus the value agrees with \(\mathfrak U\). This is a finite convex formulation of the actual optimized path coefficient, not an assertion that the classical certificate equals \(\tau\).

### Relation to nonlinear Poincaré inequalities

The right-hand side of (1) is the established target-metric notion of a nonlinear Poincaré constant, with the target unrestricted, or equivalently with target \(\ell_\infty^n\); compare [Mendel–Naor's definition](https://www.ias.edu/sites/default/files/math/csdm/12-13/mmendel_nonlinear_spectral_calculus_and_super_expanders.pdf#page=2). Indeed given any map to a metric space, take its edge distances as lengths. The graph shortest-path metric is then at least the pulled-back metric by triangle inequality, with the same length budget. Conversely take \(d_\ell\) itself as target, passing to its quotient if it is a pseudometric; its edge distances can only be smaller than the chosen lengths. The finite distance-coordinate map embeds any resulting \(n\)-point metric isometrically in \(\ell_\infty^n\). Thus the specific assertion here is equality **with the optimized unsigned flow certificates**, not the definition or novelty of the target-metric constant on its own.

## 3. Sharp logarithmic loss

For positive \(\ell\), apply [Bourgain's 1985 embedding theorem](https://doi.org/10.1007/BF02776078) to \(d_\ell\): there is a Euclidean-valued map \(h\) with
\[
    \frac{d_\ell(x,y)}{C_0\log(2n)}
                  \le\|h(x)-h(y)\|\le d_\ell(x,y).
\]
Apply the chain Poincaré inequality separately to its scalar components. The right-hand edge gradient bound is \(\|h(x)-h(y)\|\le\ell_{\{x,y\}}\) on every graph edge. Consequently
\[
     \sum_{\{x,y\}}\pi_x\pi_y d_\ell(x,y)^2
         \le C_0^2\log^2(2n)\,\tau\sum_e c_e\ell_e^2.
\]
The result extends to nonnegative lengths by continuity. This uses the standard Bourgain theorem, with no claim of a new metric embedding.

For a lower example use lazy simple random walk on any fixed-degree family of regular expanders of growing order. Their \(\tau\)'s are uniformly bounded, their stationary measures uniform, and \(\sum_e c_e=1/4\). Use \(\ell_e=1\) in the homogeneous ratio version of (1). Bounded degree gives graph balls of radius \(b\log n\) cardinality at most \(n/2\) for a fixed small \(b>0\). Thus a fixed positive fraction of unordered pairs have graph distance at least \(b\log n\), and the numerator is \(\Omega(\log^2 n)\). It follows that even optimizing splittings **and** edge lengths within this method does not reduce its worst gap below order \(\log^2 n\). Sinclair used the same expander-distance idea for the logarithmic lower bound on **unelongated** congestion (the linear-distance, not the squared-distance coefficient).

## 4. Prior-work scope

The underlying nonlinear-metric Poincaré viewpoint is older, as above; the Bourgain comparison and the expander distance obstruction are standard there (see also the attribution to [Linial–London–Rabinovich in Mendel–Naor](https://www.ias.edu/sites/default/files/math/csdm/12-13/mmendel_nonlinear_spectral_calculus_and_super_expanders.pdf#page=3)). The original [Diaconis–Stroock (1991)](https://projecteuclid.org/journals/annals-of-applied-probability/volume-1/issue-1/Geometric-Bounds-for-Eigenvalues-of-Markov-Chains/10.1214/aoap/1177005980.pdf) gives geometric path upper estimates. [Sinclair (1992), §3, Theorem 5′](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/ConvergeRates/Sinclair1992.pdf#page=11) makes the unit-length elongated coefficient splittable, and §3 Theorem 8 and its discussion compare optimal **unelongated** flow to conductance, including its standard expander obstruction. The exact all-length minimization and the common metric dual in (1) are different from that unelongated linear program. In support-graph preconditioning, the exact signed factorization and eigenvalue recovery are prior as cited in §1, and [Chen–Gilbert–Toledo](https://www.math.tau.ac.il/~stoledo/Pubs/splitting.pdf) analyze norm bounds and congestion–dilation for given embeddings. [Chen–Guo–Vigoda–Yang, arXiv:2609.20717 v2, §5.2 and Lemmas 23/28](https://arxiv.org/pdf/2609.20717v2#page=21) randomize routes before Cauchy–Schwarz to get unsigned **routing energy** times support congestion; this is another upper certificate, not the exact dual of the optimized classical coefficient. The relevant comparisons do not imply that \(\mathfrak P\) is a lower bound on their energy/support refinement. A bounded search found no source giving the three-way optimized unsigned identity (1); it is not a claim of priority for the standard signed formula or for generic congestion bounds.

The note does not claim a solution of Sinclair's unelongated congestion problem or of any unrestricted all-flow minimization formulation that forbids operator norms. The factor-two comparison for weighted trees is deliberately excluded pending exact comparison to the earlier [Liu–Ma–Wu finite-tree bounds](https://doi.org/10.1007/s11425-015-5044-y).

## Reviewed companion from the December campaign

Full cold proof PASS: signed path second moment lies between electrical mean-before-square exact τ (prior) and unsigned path second moment Θ(log²n). Lazy bridge endpoint density≥π_y/2 at t=ceil(2τ log(2/π_min)). Conditional on retained skeleton and last-exit blocks, reversing one deleted closed block preserves both all last-exit times and reversible bridge weight and negates antisymmetric sum, so conditional expectation is loop-erased path sum; Jensen. Divergence-free component is stationary Q martingale with variance t||h||²; gradient exact variance τ, triangle/Cauchy gives τ+t. Expander trace lower bound Ω(log n); cycle rotations split circulation constant vs gradient space and shortest path mean square distance gives exact formula. Distinct from incumbent unsigned optimality and credited electrical Thomson projection. See [aldous-fill-signed-path-covariance-sharp](supporting/aldous-fill-signed-path-covariance-sharp.md).
