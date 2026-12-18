# Lanoue Open Problem 4 at the critical singularity: exponential marks and Poisson locations

In [Lanoue, *The Metric Coalescent* (2014), §10.2, printed p. 58](https://arxiv.org/pdf/1406.1131#page=58), Open Problem 4 asks for a small-time local marked Poisson limit in the square. The inverse-square rate is one of Lanoue's two motivating rates in §1.3, printed pp. 4–5. Here is an explicit positive answer in that case. The [integrable-rate proof](lanoue-metric-coalescent-integrable-poisson-tangent.md) is a companion; the distinct non-Poisson supercritical obstruction is already established in [the prior note](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/5902a5764cc471c9298dd1a5e0ec3f13da9efa72). The conclusion here is at the logarithmic scale, not the supercritical natural scale.

**Theorem.** Let \(D=[0,1]^d\), \(d\ge1\), and start the metric coalescent from a probability density \(h\) on \(D\), bounded on \(D\) and continuous at an interior point \(x_0\) with \(h_0=h(x_0)>0\). Take a continuous positive radial rate \(\phi:(0,\infty)\to(0,\infty)\) such that
\[
  \lim_{r\downarrow0}r^d\phi(r)=\lambda\in(0,\infty).
\]
Thus this includes \(\phi(r)=r^{-d}\), with \(\lambda=1\). Set \(L=\log(1/t)\), \(b=tL\), \(r_t=b^{1/d}\), \(v_d=|B(0,1)|\), and \(c=\lambda v_d h_0/2\). Then
\[
 \Xi_t=\sum_{x\in\operatorname{supp}\mu_t}
       \delta_{\left((x-x_0)/r_t,\ \mu_t(\{x\})/b\right)}
 \ \Longrightarrow\
 \operatorname{PPP}\left(da\,\frac{h_0}{c^2}e^{-w/c}\,dw\right)
 \quad\text{vaguely on }\mathbb R^d\times(0,\infty).
\]
In particular the limiting spatial locations form a homogeneous Poisson process of finite intensity \(2/(\lambda v_d)\), with independent exponential marks of mean \(c\). This describes the limit on the positive-mark space; convergence of the uncut spatial support counts of the prelimit does not follow automatically.

### 1. Finite-token probabilities

Use the first \(k\) token positions and independent pair clocks, as in [Lanoue §§2.1, 3, in particular Lemma 3.4, printed pp. 6–7 and 22](https://arxiv.org/pdf/1406.1131#page=22). A clock between two currently surviving representatives merges to the smaller label. The evolution of the first \(k\) labels uses only those labels and their mutual clocks. Their time-\(t\) locations conditional on the measure trajectory through time \(t\) are iid with law \(\mu_t\). For a diffuse initial law all labels have distinct initial locations almost surely; a surviving representative retains its initial location.

Fix \(j,k_1,\ldots,k_j\ge1\), with \(k=\sum_i k_i\), and partition the first \(k\) labels into consecutive specified groups of these sizes. For any nonnegative continuous compactly supported spatial functions \(f_i\), conditional iid sampling expresses
\[
 \mathbb E\sum_{(a_i,w_i)_{1\le i\le j}}^{\ne}
   \prod_{i=1}^j f_i(a_i)w_i^{k_i}                                      \tag{1}
\]
as \(b^{-k}\) times the expected test of the distinct group locations on exactly this token partition. The true merger forest on the event has one rooted tree per group, root the smallest label, and edges oriented from smaller parent to larger child. A child must have received all its descendants before it dies into its parent. For a fixed such forest \(F\), let \(\mathcal A_F\subset[0,1]^{k-j}\) be the inequalities implementing that order in the normalized clock times \(\tau_e\). Given the initial positions, an upper bound for the forest contribution is the product of independent forest densities
\[
 {\bf1}_{\mathcal A_F} \prod_{e\in F}
   t\phi(|z_e|)\exp[-t\tau_e\phi(|z_e|)]\,d\tau_e,\qquad
     z_e=x_{\mathrm{child}(e)}-x_{\mathrm{parent}(e)}.                   \tag{2}
\]
A sufficient event, for a lower bound, also requires that all nonforest pair clocks exceed \(t\), giving the factor
\(\exp[-t\sum_{\{u,v\}\notin F}\phi(|x_u-x_v|)]\).
Indeed under that restriction and the edge order both endpoints survive at every prescribed meeting, and the group partition follows. The sufficient events for distinct forests are disjoint, since they describe exactly the pairs whose clocks ring by \(t\). Thus sum both bounds over the finite set of forests. This does not make any independence assumption for the surviving clusters.

### 2. The logarithmic edge law and the separation of scales

For a fixed forest use coordinates \(x_{\mathrm{root},i}=x_0+r_t a_i\) and \(z_e\) for all other vertices. The tree change of nonroot positions to edge displacements is triangular with unit Jacobian. This leaves \(b\) per root and the factors (2) divided by \(b\) per edge, exactly cancelling \(b^{-k}\). The density is the product of the \(k\) initial \(h(x_v)\) and the restrictions \(x_v\in D\). Interpret \(h\) as extended by zero outside \(D\).

For each edge, restrict first to \(t^{1/d}<|z_e|<1\) and write \(z_e=t^{u_e/d}\omega_e\), \(0<u_e<1\), with \(\omega_e\) on the unit sphere and its uniform probability measure \(d\bar\sigma\) (the two-point measure if \(d=1\)). Polar coordinates, with sphere area \(dv_d\), turn its normalized factor into
\[
 b^{-1} t\phi(|z_e|)e^{-t\tau_e\phi(|z_e|)}\,dz_e\,d\tau_e
  = v_d\, t^{u_e}\phi(t^{u_e/d}) e^{-t\tau_e\phi(t^{u_e/d})}
        \,du_e\,d\bar\sigma(\omega_e)\,d\tau_e.                         \tag{3}
\]
On this logarithmic interval the right side has a uniformly bounded density and tends pointwise to \(\lambda v_d\): the prefactor tends by hypothesis and \(t\phi(t^{u_e/d})=O(t^{1-u_e})\). The omitted \(0<|z_e|\le t^{1/d}\) has integrated normalized mass at most \(v_d/L\), since \(1-e^{-t\phi(q)}\le1\). The omitted \(1\le |z_e|\le\operatorname{diam}D\), if nonempty, has mass \(O(1/L)\) by the rate bound on this compact annulus. The full normalized edge measure on permitted displacements therefore has uniformly bounded mass. By product domination with \(\|h\|_\infty^k\) and bounded supported root tests, the union of any omitted edge contributes \(O(1/L)\) for a fixed forest; the order and nonforest factor only reduce it.

For almost every set of logarithmic exponents all \(u_e\) are distinct. All \(z_e\to0\), and all vertices of the forest converge to the interior point \(x_0\), so the spatial density product converges to \(h_0^k\). More importantly, the omitted-clock factor tends to 1 on these same configurations. Within a tree the difference of any two vertices is the signed sum of the edges on the unique path between them. There is one biggest length, corresponding to the smallest exponent \(u_*\); every other length is smaller by a power of \(t\), so the norm of the difference is asymptotic to \(t^{u_*/d}\), uniformly in the directions for fixed exponents. Across two trees the difference is the sum of the disjoint root paths plus \(r_t(a_i-a_\ell)\). If there is at least one edge in those paths, the same largest length dominates also the root term, since \(r_t/t^{u_*/d}=t^{(1-u_*)/d}L^{1/d}\to0\). In all these cases the scaled rate is \(O(t^{1-u_*})\to0\). If the two vertices are both roots of different trees, then for almost every \((a_i,a_\ell)\) they are distinct, and their scaled rate is \(O\big(1/(L|a_i-a_\ell|^d)\big)\to0\). No bound uniform in the root separation is required for this pointwise convergence: the nonforest factor is at most 1, and (3) already dominates the whole normalized integrand even for arbitrarily close scaled roots. These cases exhaust every omitted pair.

Both forest bounds therefore have the same limit by dominated convergence. The \(\omega_e,u_e\) variables integrate to 1 under their normalized limiting laws, and the time variables give \(|\mathcal A_F|\). Summing over forests factorizes across the specified groups. Consequently (1) tends to
\[
 \prod_{i=1}^j \left(\int_{\mathbb R^d} f_i(a)\,da\right)
       \left[h_0^{k_i}(\lambda v_d)^{k_i-1}
             \sum_{T\text{ on }[k_i]}|\mathcal A_T|\right].            \tag{4}
\]

### 3. Exact moments and passage to the Poisson process

For \(m\ge1\), the number of admissible linear orderings of the edges of a fixed tree \(T\) with \(m\) labels equals \((m-1)!|\mathcal A_T|\). Every unconstrained chronology of successively merging two currently surviving representatives, always keeping the smaller label, gives exactly one such tree with an admissible order; conversely each linear order counted this way is such a chronology. With \(\ell\) representatives there are \(\binom{\ell}{2}\) choices. Hence
\[
 \sum_{T\text{ on }[m]}|\mathcal A_T|
   =\frac{\prod_{\ell=2}^m\binom{\ell}{2}}{(m-1)!}
   =\frac{m!}{2^{m-1}},
\]
including \(m=1\) by the empty-product convention. Thus the bracket in (4) is \(h_0\,m!c^{m-1}\). The measure \(\nu(dw)=h_0w c^{-2}e^{-w/c}\,dw\) on \([0,\infty)\) has these moments in degrees \(m-1\), and is determined by them, as it has a finite exponential moment in a neighborhood of the origin.

Here are details that ensure (4) is enough on the positive-mark space. For a bounded spatial window \(W\) let \(Z_t(W)=\sum_{a\in W}w\). Uniformly as \(t\downarrow0\),
\[
       \mathbb E Z_t(W)^k\le k! C_W^k.                                 \tag{5}
\]
In fact sample \(k\) tokens conditional on \(\mu_t\), and decompose the event that their final locations all lie in the window by the actual forest. For every vertex choose either to be a root or choose a smaller parent, giving at most \(\prod_{i=1}^k i=k!\) forests. Drop the timing constraints and use the upper probability that every edge clock rings by \(t\). By the normalized edge measure bound in §2, \(\sup_x\int_D (1-e^{-t\phi(|y-x|)})h(y)\,dy\le C b\). Integrate these factors leaf-first and then use a root-window bound \(b\|h\|_\infty |W|\) per root. This gives (5) after division by \(b^k\).

For each fixed tuple of compact spatial tests \(f_i\ge0\), take the expected \(\Xi_t\) factorial measure in \(j\) ordered distinct indices, multiply its integrand by \(\prod_i f_i(a_i)w_i\), and project to the mark coordinates \([0,\infty)^j\). These finite measures have uniformly bounded exponential moments at a sufficiently small positive argument by (5): their total exponentially weighted masses are bounded by a constant times \(\mathbb E[Z_t(W)^j e^{\epsilon Z_t(W)}]\) for a common bounded \(W\). Their mixed moments converge by (4). Tightness, uniform integrability and uniqueness of the Laplace transform near the origin give weak convergence to the corresponding product of \(\nu\), with factors \(\int f_i\). Let mark tests be continuous supported away from 0 and divide by each \(w_i\); this is a bounded continuous test on the closed mark half-line. Finite sums of tensor products then prove convergence of the ordinary factorial measures on compact subsets of the positive-mark space. In making that approximation the mass on any compact mark window with lower mark \(\varepsilon>0\) is bounded in expectation by the corresponding moment of \(Z_t(W)/\varepsilon\).

The same inequality makes \(\Xi_t\) tight vaguely and gives uniform exponential moments of its compact-set counts. On any subsequential point-process limit, factorial integration against products of compact continuous tests is continuous by finite inclusion–exclusion over coincidences of indices, and (5) supplies uniform integrability. The limiting mixed factorial measures are therefore the product powers of \(da\,\nu(dw)/w\). They determine the point process: for relatively compact Borel sets with intensity-null boundaries the joint count vectors have matching factorial moments and some exponential moment, hence the joint count law is Poisson on disjoint such sets. A countable rectangle basis of such sets determines the law. Every subsequential limit is thus the displayed marked Poisson process.

The density formula integrates to \(h_0/c=2/(\lambda v_d)\), and its normalized mark law is exponential of mean \(c\). For \(d=2\), \(\phi(r)=r^{-2}\), this is spatial intensity \(2/\pi\) and mean mark \(\pi h(x_0)/2\). This is a fixed-time tangent, not a time-reversed process theorem (Lanoue Open Problem 3). Targeted searches for the exact OP4 and logarithmic/critical metric-coalescent tangents found no prior formula for this regime.
