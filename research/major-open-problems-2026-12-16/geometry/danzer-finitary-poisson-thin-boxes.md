# Local randomness cannot produce a Danzer process

Research manuscript, 17 December 2026. Independently proof-checked here; literature screening is preliminary. A stationary obstruction for the classical Danzer problem, not a resolution for unrestricted deterministic sets or arbitrary stationary processes. The argument also gives a volume-preserving anisotropic Poisson limit.

**Theorem.** Let \(X\) be a stationary simple point process in \(\mathbb R^d\), \(d\ge2\), of finite intensity \(\lambda\), obtained as a finitary translation-equivariant factor of a homogeneous (possibly marked) Poisson process. The finitary condition means that, for each fixed bounded cube, its output restriction is almost surely determined exactly by a finite-radius input observation, relative to a conull set of allowable completions. No tail or moment hypothesis on that radius is imposed. For a unit vector \(e\) define the determinant-one map
\[
 A_{L,e}x=L^{-1}(x\cdot e)e+L^{1/(d-1)}\operatorname{proj}_{e^\perp}x .
\]
Then the following hold.

1. For any fixed bounded Borel \(W\),
\[
 \liminf_{L\to\infty}\ \inf_e
 \Pr\bigl\{X(A_{L,e}^{-1}W)=0\bigr\}\ \ge\ e^{-\lambda |W|}.           \tag{1}
\]
In particular almost surely \(X\) is **not** Danzer: take a volume-one cube with one axis along any specified direction. The empty rescaled compact boxes then have volume one and arbitrarily large length.
2. Except for at most countably many **unoriented** directions \(e\), \(A_{L,e}X\) converges to the homogeneous Poisson process of intensity \(\lambda\). More precisely, for every fixed finite list of disjoint bounded Borel target windows, the count vector converges in total variation to independent Poisson variables of the corresponding means. An admissible \(e\) is any direction for which the reduced Palm process almost surely has no point on \(\mathbb R e\setminus\{0\}\). In the isotropic case every fixed direction is admissible.

The same assertions before the almost-sure claim apply under the local-subset approximation property explicitly used below, without requiring that a particular factor implementation be supplied.

## 1. Certified finite-range subsets

Let \(U\) be independent uniform shift of the unit cube lattice, and condition on \(U=u\). For the reference cube take the conditional distribution of the output restriction given the input within distance \(R\) of the cube. Use its unique configuration when this conditional law is a point mass, and use the empty configuration otherwise. Transport this decoder to each cube of the shifted grid by translating the input. This produces \(Y_R\subseteq X\) almost surely. With \(U\) fixed, \(Y_R|B\) for a bounded set \(B\) depends only on input in the \(D_R=R+2\sqrt d\) neighborhood of \(B\), so restrictions to sets separated by more than \(2D_R\) are independent conditionally on \(U\).

For measurability, restrictions are random configurations in standard Borel spaces; the regular conditional probability kernel is measurable, and the set of Dirac probabilities has a measurable inverse to the Dirac embedding. In particular certification is itself a finite-input, observable test: on a countable separating generator all conditional probabilities are 0 or 1 exactly when the kernel is Dirac. No unobservable choice of a valid radius is used. The conull-set formulation of finitary coding implies eventual certification: for each integer \(R\), almost every given local input has conditional completions in the allowable conull set with probability one. If an allowable completion has coding radius at most \(R\), all allowable completions of that local input give the same output restriction, so the kernel is Dirac. Taking countably many \(R\) and cubes is harmless, and integrating over the independent grid shift preserves these almost-sure statements.

With \(U\) averaged, \(Y_R\) and \(X-Y_R\) are stationary, by simultaneous translation of the input and the grid phase. Write \(\delta_R\) for the intensity of \(X-Y_R\). Eventual certification and dominated convergence of the integrable count in a unit cube give \(\delta_R\to0\). Thus for every bounded Borel \(B\),
\[
 \mathbb E(X-Y_R)(B)=\delta_R |B|,\qquad
 \mathbb E[Y_R(B)\mid U]\le\lambda |B|.                               \tag{2}
\]
The conditional bound holds since \(Y_R\subseteq X\) and \(X\) is independent of \(U\). These are the only coding facts used below. Intensity zero is trivial, so assume \(\lambda>0\).

## 2. Uniform void bound

Let \(B=A_{L,e}^{-1}W\), \(v=|W|\), and choose a fixed enclosing ball of radius \(M\) for \(W\). Along \(e\), \(B\) lies in an interval of length \(2ML\); its transverse radius is at most \(M h\) for \(h=L^{-1/(d-1)}\). Its section volume normal to \(e\) is at most \(C_M/L\) at every position. Fix \(R\), and split this axial interval into retained slabs of length \(b=\sqrt L\) separated by gaps of fixed length \(g_R>2D_R\). Ignore any leftover slab of length at most \(b+g_R\). The discarded volume is \(O_{M,R}(1/b+b/L)=o(1)\), uniformly in \(e\). Counts of \(Y_R\) in the retained intersections \(B_j\) are conditionally independent given \(U\).

By (2), \(p_j(U):=\Pr(Y_R(B_j)>0\mid U)\le\lambda |B_j|=O_M(b/L)\), and \(\sum_j p_j(U)\le\lambda v\). The conditional probability of vacancy of all retained blocks is therefore
\[
 \prod_j(1-p_j(U))\ \ge\ \exp\bigl(-\lambda v-O_{M,\lambda}(b/L)\bigr).
\]
Removing the probabilities of an original point in discarded pieces or a missing original point anywhere in \(B\) costs at most \(\lambda o(1)+\delta_R v\) by first moments. First \(L\to\infty\), then \(R\to\infty\), proves (1).

Take \(W\) a compact cube of volume one. For each of arbitrarily many fixed large \(L\), the corresponding long compact box is empty with positive probability. The factor \(X\) is ergodic under \(\mathbb Z^d\) translations, since a marked Poisson input is (split it into iid unit cube observations). The event that some integer translate of this deterministic box is empty is measurable, invariant and has positive probability, hence probability one. Intersect over a countable sequence of lengths tending to infinity. This rules out the Danzer property without any measurability issue for an uncountable collection of convex bodies.

## 3. Vanishing double hits in the generic-direction limit

Let \(W=\bigcup_{i=1}^{m} W_i\) be a finite union of disjoint bounded Borel windows. Use the same retained slabs and split each further into axial subslabs of lengths at most one. For a retained block say two subslabs are close if their axial intervals are at distance at most \(2D_R\), counting a subslab as close to itself. For any point of \(B\), a point in a close subslab has Euclidean distance at most \(H_{M,R}=2D_R+2+2M\) for \(L\ge1\), and the transverse difference is at most \(2Mh\).

The expected number of original points in \(B\) having any distinct original neighbor of these two properties is at most
\[
 \lambda v\,\Pr^0\bigl\{\exists y\ne0:\ |y|\le H_{M,R},\
   |\operatorname{proj}_{e^\perp}y|\le 2Mh\bigr\}.                    \tag{3}
\]
This is the Campbell–Palm formula, with the neighbor condition relaxed outside \(B\). For fixed \(R\) the Palm configuration is locally finite. As \(L\to\infty\) the event in (3) decreases to having a nonzero Palm point on \(\mathbb R e\) in the bounded ball, whose probability is zero for an admissible \(e\).

For two non-close subslabs of the same block, their \(Y_R\) counts are independent conditionally on \(U\), with each mean at most \(\lambda C_M/L\). The number of ordered such pairs over all blocks is \(O_M(L b)\), so their expected ordered \(Y_R\)-point pair count is \(O_{M,\lambda}(b/L)\). For any block with at least two \(Y_R\) points, each point has either a close neighbor or a non-close neighbor inside that block. Bound the first count by (3), and the second by the ordered far-pair count. Therefore, writing \(N_j=Y_R(B_j)\),
\[
                   \sum_j \mathbb E[N_j{\bf 1}_{N_j\ge2}]=o(1)       \tag{4}
\]
for fixed \(R\) and admissible \(e\). Neither step uses a second moment of \(X\): (3) uses a bounded Palm event and the far-pair moment uses independence of the truncated marginals. Conditional versions of these bounds are uniform in \(U\), since the near term is dominated by \(X\) itself and \(X\) is independent of \(U\).

The excluded axes are countable. For each integer \(a\), form a finite measure on the space of unoriented axes by averaging the counting measure of all Palm directions \(\operatorname{span}(y)\), \(0<|y|\le a\), divided by one plus their number. An axis has positive probability to occur in that ball only if it is an atom of this finite measure. Union over \(a\). If \(X\) is isotropic, the finite measure is rotation invariant and has no atoms for \(d\ge2\).

## 4. Poisson convergence in total variation

In block \(j\), retain the count vector only if it contains exactly one \(Y_R\) point, and record its window label \(i\). Otherwise record zero. Given \(U\), these independent categorical vectors have probabilities \(p_{ji}\), with total \(p_j=\sum_i p_{ji}=O_{M,\lambda}(b/L)\). The original window counts and the sum of these categorical vectors differ with probability at most
\[
  \delta_R v + \lambda\,|\text{discarded pieces of }B|
               + \sum_j\mathbb E[N_j{\bf 1}_{N_j\ge2}]
        =\delta_R v+o(1).                                             \tag{5}
\]
One categorical vector is within total variation \(2p_j^2\) of a vector of independent Poisson counts of means \(p_{ji}\). This follows by comparing their total counts at 0, 1, and above 1: given one count the label laws are identical. Independence by blocks and summation give error at most \(2\sum_j p_j^2=O_M(b/L)\), also after conditioning on \(U\).

The summed Poisson means are \(\Lambda_i(U)=\sum_j p_{ji}\le \lambda |W_i|\). Their total expected mean deficit is at most the right hand side of (5), using the identical first-moment bound for the difference between the original and the categorical counts. Adding independent Poisson variables with the deficit means costs at most that total deficit in expected total variation. Combining these couplings and sending first \(L\to\infty\) and then \(R\to\infty\) proves the asserted joint count limit. Convergence of the whole point process in the vague topology follows, for example, by approximating compactly supported nonnegative continuous functions by simple functions on bounded boxes in the Laplace functional; stationarity and the determinant-one scaling give a uniform first-moment bound on the approximation error.

## 5. General stationary obstruction: finite-volume mixing

This subsection needs no factor representation for its first conclusion. For a stationary point process \(X\) let \(\alpha_{v,v}(r)\) be the supremum of \(|P(E\cap F)-P(E)P(F)|\) over events determined by the restrictions to bounded Borel sets \(C,D\) of volumes at most \(v\), with \(\operatorname{dist}(C,D)\ge r\). No diameter bound is imposed. If \(\alpha_{v,v}(r)\to0\) for each fixed \(v\), the void bound (1) holds. In fact fix an integer \(m>\lambda v\) and a separation \(r\). Split \(A_{L,e}^{-1}W\) into \(m\) successive axial pieces of volume \(v/m\), possible since section measure is absolutely continuous in the axial coordinate. Remove axial collars of width \(r\) on each side of the dividing planes. Their total volume is \(O_{M,m,r}(1/L)\), and the remaining pieces are mutually \(r\)-separated. For the simultaneous vacancy of those pieces, the product of individual probabilities is at least \((1-\lambda v/m)^m\) by Markov's inequality. Its error as an estimate for the actual joint probability is at most \((m-1)\alpha_{v,v}(r)\), by successively taking the union of preceding pieces (still of volume at most \(v\)). Including the discarded collars costs at most their first moments. Take \(L\to\infty\), then \(r\to\infty\), then \(m\to\infty\).

Conversely, if a stationary finite-intensity process is almost surely Danzer, take \(W\) a unit-volume cube. For every fixed \(m>\max(1,\lambda)\) and \(r\), its vacancy probability is zero, so the preceding finite-\(r\) argument gives the explicit obstruction
\[
              \alpha_{1,1}(r)\ \ge\ \frac{(1-\lambda/m)^m}{m-1}>0.     \tag{6}
\]
Thus unit-volume observations must retain long-range dependence at every scale. This is a uniform finite-volume coefficient, not ordinary translation mixing of two fixed windows.

The finitary class has this uniform mixing property as well. If the two regions have distance greater than \(2D_R\), compare their events under \(X\) to the same events under \(Y_R\), with each discrepancy bounded by \(\delta_R\) times the region's volume. Condition on \(U\), making the two \(Y_R\) events independent. Their conditional probabilities are, in mean absolute difference, within the same discrepancies of the two constant \(X\)-event probabilities, because \(X\) is independent of \(U\). Expanding the conditional product thus gives \(\alpha_{v,v}(r)\le4v\delta_R\) for \(r>2D_R\). No comparable Poisson limit is claimed for arbitrary finite-volume mixing without further anti-clustering.

## 6. Context and prior

Solomon–Weiss, [*Dense forests and Danzer sets*](https://www.numdam.org/articles/10.24033/asens.2303/), rule out several structured deterministic candidates, including cut-and-project sets and certain substitution constructions. Solan–Solomon–Weiss, [*On Problems of Danzer and Gowers and Dynamics on the Space of Closed Subsets of \(\mathbb R^d\)*](https://doi.org/10.1093/imrn/rnw204), prove the independent obstruction that no Danzer set meets all unit-volume convex bodies with a uniform finite multiplicity bound. Neither statement implies (1) for local random factors. Finitary Poisson factors are standard; see [Holroyd, Lyons and Soo, *Poisson splitting by factors*](https://doi.org/10.1214/11-AOP651), and [Soo–Wilkens, *Finitary isomorphisms of Poisson point processes*](https://arxiv.org/abs/1805.04600). Classical rare-event and Poisson approximation methods underlie §4; the geometric ingredients here are anisotropic *deterministic* observation windows, a Palm criterion excluding exactly aligned local clusters, and finite-range approximation in pointwise intensity loss, with no tail hypothesis. No claim is made for measurable factors lacking the local-subset approximation, ordinary weak mixing, or arbitrary finite-density Danzer sets. Targeted searches did not locate the exact statements, but priority is provisional.
