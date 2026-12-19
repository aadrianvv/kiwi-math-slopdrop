# The smallest width of a high-dimensional typical Poisson–Voronoi cell has a limit

Let \(K_d\) be the typical Poisson–Voronoi cell in \(\mathbb R^d\), with the nucleus at zero and arbitrary intensity \(\lambda_d>0\). Write \(v_d\) for the unit-ball volume and \(R_d=(\lambda_d v_d)^{-1/d}\). There is a deterministic \(w_*\) such that
\[
 R_d^{-1}\operatorname{width}(K_d)\ \xrightarrow{\mathbb P}\ w_*.
 \tag{1}
\]
Here width is the **minimum**, not mean, width. This answers Conjecture 35, also stated immediately following Proposition 2 of [Irlbeck–Kabluchko–Müller, arXiv:2506.02607v1, Introduction](https://arxiv.org/html/2506.02607v1#S1) in their unit-radius normalization \(\lambda_d=1/v_d\). The same question remained open in [Irlbeck's September 2026 thesis, Chapter 5, Conjecture 5.30, printed p. 167](https://pure.rug.nl/ws/portalfiles/portal/1564369981/Complete_thesis.pdf). For general intensities we use the scale specified by this normalized model and Euclidean dilation: the displayed general-intensity radius in the cited version is inverted (for \(\lambda_d\) fixed, \(R_d\) is asymptotic to \(\sqrt{d/(2\pi e)}\)). The cited bounds \(2\sqrt5/(2+\sqrt5)\le w_*\le3/2\) continue to hold; we give a convergent deterministic variational characterization, not a closed-form numerical value.

For a finite tuple \(z=(z_1,\ldots,z_j)\) with \(1\le |z_i|\le2\), let
\[
 C(z)= B^{j+1}\ \cap\ \bigcap_{i=1}^j\{x:x\cdot z_i\le|z_i|^2/2\},
\]
using one extra coordinate perpendicular to the span. Call the tuple feasible if every nonempty principal submatrix \(G_I\) of its Gram matrix \(G=(z_i\cdot z_l)\) satisfies \(\det G_I\ge1\). Allow the empty tuple, giving the unit ball. Then
\[
 w_*=\inf_{j\ge0}\ \inf_{z\ {\rm feasible}}\operatorname{width} C(z).
 \tag{2}
\]
Moreover, if \(w_M\) denotes the minimum in (2) with \(j\le M\), then for \(M\ge2\)
\[
 0\le w_M-w_*\le 4/\sqrt{\lfloor M/2\rfloor}. \tag{3}
\]
Each \(w_M\) is given by finitely many compact semialgebraic optimizations. Thus (2) specifies the constant to any desired precision in principle; no optimization over a random polytope or over unbounded ambient dimension is required for a given accuracy.

### 1. Which bounded finite configurations occur

After dividing \(K_d\) and its generating nuclei by \(R_d\), the process of other nuclei \(\Pi_d\) has intensity \(1/v_d\), and the halfspace of \(z\in\Pi_d\) is \(H_z=\{x:x\cdot z\le |z|^2/2\}\). For each fixed \(j\) and bounded configuration coordinates, the mean number of ordered distinct \(j\)-tuples with Gram matrix in a Borel set \(U\) is
\[
 A_{d,j}\int_{U\cap\{G>0\}}(\det G)^{(d-j-1)/2}\,dG,\qquad A_{d,j}=d^{O(j^2)}.
 \tag{4}
\]
Here \(A_{d,j}\) and its reciprocal are bounded by powers of \(d\) for fixed \(j\). To see the normalization, the standard Gram change of variables, obtained also by using the density of the Gram matrix of \(j\) independent standard Gaussian columns, gives \(\pi^{dj/2}/\Gamma_j(d/2)\) for Lebesgue measure of columns, where \(\Gamma_j(t)=\pi^{j(j-1)/4}\prod_{i=1}^j\Gamma(t-(i-1)/2)\) and \(dG\) is Lebesgue measure on the upper-triangular entries. Multiply by \(v_d^{-j}\) and use the fixed-shift Gamma ratios. This is the Gram version of the fixed-size Blaschke–Petkantschin transformation used in §3.7 of the source; the subset condition below comes from using all overlap sizes.

Consequently, for each fixed \(M,R,\delta>0\), with probability tending to one every ordered tuple of length at most \(M\) in \(RB^d\) has Gram determinant at least \(1-\delta\); the same is true simultaneously for all its nonempty subsets. Indeed, the bounded Gram domain has finite Lebesgue volume depending only on \(M,R\); use (4) and Markov's inequality for determinant below \(1-\delta\), one fixed length at a time.

Conversely, let \(G_0\) be any fixed real \(j\)-by-\(j\) Gram matrix with every nonempty principal determinant **strictly** greater than one. For each neighborhood of \(G_0\), a tuple in that neighborhood occurs with probability tending to one. For this, independently color the Poisson points uniformly with the \(j\) slot colors, requiring one point of each color in its designated slot. Count tuples in a sufficiently small fixed neighborhood \(U\) whose closure stays positive definite. The expectation of the count is bounded below by \(d^{-O(1)}D_-^{d/2}\), where \(D_-=\min_{\overline U}\det G\), by (4) and the fixed coloring intensity factor \(j^{-j}\). Disjoint pairs of tuples contribute the square of the mean by the factorial formula. If their nonempty overlap consists of slots \(I\), their entire Gram matrix \(M'\) has the two \(j\)-by-\(j\) principal matrices in \(U\), with overlap submatrix \(G_I\). The determinant inequality
\[
 \det M'\le\frac{\det G^{(1)}\,\det G^{(2)}}{\det G_I}
\]
follows by conditioning the Gram matrix on the common columns and applying the block determinant (Hadamard–Fischer) inequality to the remaining Schur complement. It includes the case of identical tuples. All entries of \(M'\) are bounded by Cauchy–Schwarz and the diagonal bounds on \(U\). Thus (4) on the \(2j-|I|\) distinct columns bounds this overlap contribution by \(d^{O(1)}(D_+^2/d_I)^{d/2}\), where \(D_+=\max_{\overline U}\det G\), \(d_I=\min_{\overline U}\det G_I\). Shrink \(U\) so \(D_+^2/(D_-^2d_I)<1\) for every nonempty \(I\), possible by strict feasibility at \(G_0\). Every overlap contribution is \(o((\mathbb EX)^2)\). The second moment proves existence. Any feasible \(G_0\) can be approximated by strictly feasible matrices by multiplying all columns by \(1+\varepsilon\), then letting \(\varepsilon\downarrow0\). There is no issue when that dilation puts a norm above two; the corresponding halfspace then does not cut the unit ball.

### 2. Finite approximation of any width witness

For \(z\ne0\) put \(w_z=2z/|z|^2\). The polar of the normalized typical cell is \(P=\operatorname{conv}(\{0\}\cup\{w_z:z\in\Pi_d\})\); this hull is compact since the generating set is bounded and its only possible accumulation point is 0. For a convex \(Q\) containing an origin ball write \(p_Q\) for its gauge. Thus \(h_{Q^\circ}(u)=p_Q(u)\), and \(\operatorname{width}(Q^\circ)=\min_{|u|=1}[p_Q(u)+p_Q(-u)]\).

We use an elementary dimension-free approximation. If \(Q\subset RB\) is a convex hull of generators containing \(bB\) and \(u\) is a unit vector, approximate each of the two boundary points \(\pm u/p_Q(\pm u)\) by the average of \(N\) respective generators. There exist averages with error at most \(R/\sqrt N\): use independent draws from a probability distribution giving the point as a convex combination and compute the mean squared error. The hull \(Q'\) of the at most \(2N\) selected generators together with \(bB\) is a subset of \(Q\). Subadditivity of its gauge and \(p_{Q'}(v)\le|v|/b\) imply
\[
 p_{Q'}(\pm u)\le \left(1+\frac R{b\sqrt N}\right)p_Q(\pm u). \tag{5}
\]
Compactness permits using an exact minimizing direction. If the generating set already includes \(bB\), selected points from it need not be separately kept. If \(Q,Q'\) contain the unit ball, \(p_Q(\pm u)\le1\), so the total error in width for \(R=2\) is at most \(4/\sqrt N\). Applied to the polars \(\operatorname{conv}(B,\{w_{z_i}\})\) of the templates in (2), and noting that feasibility passes to subsets, this proves (3). Any tuple spanning \(j\) coordinates has the same template width in all ambient dimensions at least \(j+1\): the unit ball and all constraints are rotation invariant on the orthogonal complement of the tuple span, so one extra coordinate represents every direction. For fixed \(j\) the feasible Gram domain, with diagonals in \([1,4]\), is compact; its positive definiteness is forced by the principal determinants. Realize it by \(G^{1/2}\) in \(\mathbb R^j\). The polar hull of the corresponding vertices and the ball varies continuously and has a uniform origin ball, so width is continuous. All constraints and objectives, including norms/support through quantified ball inequalities, are semialgebraic. This proves the claimed finite minimization and effective description.

### 3. Convergence

Write \(\widetilde K_d=R_d^{-1}K_d\). At intensity \(1/v_d\), [Irlbeck–Kabluchko–Müller, Lemma 11](https://arxiv.org/html/2506.02607v1#S3.SS1) gives \(\widetilde K_d\subset(1+\epsilon)B^d\) with probability tending to one for any fixed \(\epsilon>0\). Also its polar is contained in \(3B^d\) with high probability since the mean number of nuclei of norm \(<2/3\) is \((2/3)^d\).

For the upper bound in probability, choose a fixed feasible tuple with template width arbitrarily close to \(w_*\). Dilate it by a factor arbitrarily close to one to make all subset determinants strict, and apply §1 with a sufficiently small Gram neighborhood. By Gram continuity its occurring template width is as close to the chosen value as desired. On the outer-ball event, \(\widetilde K_d\subset (1+\epsilon)C(z_{\rm occurred})\): dividing by \(1+\epsilon\) preserves the relevant halfspace inequalities as their right sides are positive. Take \(\epsilon\downarrow0\). This proves the upper bound.

For the other direction, fix \(0<\epsilon<1/10\), \(b=(1+\epsilon)^{-1}\), and take the simultaneous good event \(bB\subset P\subset3B\). Apply (5) with \(R=3\) to the minimum-width direction of \(P^\circ=\widetilde K_d\), producing at most \(2N\) selected polar nuclei. Ignore any \(w_z\in bB\), so all corresponding retained nuclei have norm at most \(2/b<3\). On the high-probability event of §1 all their subset Gram determinants are at least \(1-\delta\). Dilate the **nuclei** by \((1-\delta)^{-1/2}\), making every nonempty subset determinant at least one, or equivalently multiply the polar points by \(\sqrt{1-\delta}\). Let \(Q\) be the hull of the unit ball and these modified polar points. Points now inside the unit ball can be ignored (they correspond to norms above two for the dilated nuclei); the retained tuple is then feasible in (2). Since \(Q\supset\sqrt{1-\delta}\,Q'\), (5) gives
\[
 w_*\le \operatorname{width}(Q^\circ)
 \le (1-\delta)^{-1/2}\bigl(1+3/(b\sqrt N)\bigr)\operatorname{width}(\widetilde K_d).
\]
For every fixed \(N,\delta\) all these events have probability tending to one. Let \(N\to\infty\) and \(\delta\downarrow0\) after taking \(d\to\infty\). This proves the matching lower bound and (1).
