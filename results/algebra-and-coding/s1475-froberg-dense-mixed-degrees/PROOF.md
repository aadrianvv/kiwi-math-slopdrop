# Dense-regime asymptotic Fröberg theorem for arbitrary fixed generator degrees

Let \(K\) be an infinite field of characteristic zero and \(S_n=K[x_1,\ldots,x_n]\). Fix a finite list of integer generator degrees \(k\ge2\). For each \(n\), let \(I_n\subseteq S_n\) have \(s_k(n)\) generic homogeneous generators of degree \(k\), where
\[
                        \frac{s_k(n)}{n^k}\longrightarrow\alpha_k\in[0,\infty).
\]
Here generic means the common maximum-rank open condition for the finitely many multiplication maps under consideration. A degree not on the list has \(s_k=0\). Define \(p_j(\boldsymbol\alpha)\) by
\[
                  \sum_{j\ge0}p_j(\boldsymbol\alpha)z^j
                       =\exp\left(z-\sum_k\alpha_k z^k\right).
\]
Truncate this coefficient sequence at its first nonpositive entry, replacing that entry and every later entry by zero; write the result as \(p_j^+(\boldsymbol\alpha)\).

**Theorem.** For every fixed \(d\ge0\),
\[
                 \boxed{\qquad \frac{\dim_K(S_n/I_n)_d}{n^d}
                                  \longrightarrow p_d^+(\boldsymbol\alpha).\qquad}      \tag{1}
\]
There is also an exact eventual vanishing statement off the first threshold. For the fixed test degree \(d\), retain only positive \(\alpha_k\) with \(k\le d\), and let \(\tau_d\) be the first positive zero of \(t\mapsto p_d(t\boldsymbol\alpha)\), or \(+\infty\) if there is none. If \(\tau_d<1\), then \((S_n/I_n)_d=0\) for all sufficiently large \(n\). If \(\tau_d>1\), (1) is positive. At \(\tau_d=1\) only the zero limiting coefficient is asserted, not actual vanishing.

This is the dense, fixed-test-degree asymptotic form of [Fröberg (1985)](https://doi.org/10.7146/math.scand.a-12092), not its exact finite Hilbert-series statement. In particular no uniformity as the test degree grows with \(n\) is asserted. Indeed, the untruncated Fröberg expression, after substitution \(t=z/n\), converges coefficientwise to the exponential above. Its truncated \(d\)-th coefficient has the same limit \(p_d^+\): if the earliest limiting nonpositive coefficient is exactly zero in degree \(j\), then \(p_{j+1}<0\) whenever the next degree is at issue, by the recurrence in §1. Thus finite-size uncertainty about the sign at \(j\) cannot affect any leading limit. Standard exact priors include [Hochster–Laksov's first-strand theorem](https://doi.org/10.1080/00927872.1987.10487449) and the [2026 Boij–Dannetun–Lundqvist low-degree results for uniform-degree forms](https://arxiv.org/abs/2605.03872); the result here is the fixed-test-degree limit in **all** degrees and for mixed positive densities. Targeted searches for this dense regime, fixed-degree asymptotics, and the tensor/Shearer connection, and a check of the existing project's Fröberg index, found no equivalent statement. The one external ingredient is a **pure tensor-subspace dimension existence theorem**, quoted precisely below.

## 1. The local polynomial and its first threshold

Take \(d\) vertices. For each generator degree \(k\le d\) with \(\alpha_k>0\), use all \(k\)-subsets as edges of a hypergraph, assigning each such edge weight \(\rho_k=k!\alpha_k\). The intersection graph on these edges joins two when they overlap. For any edge family \(\mathcal E\) put
\[
 J_{\mathcal E}(t)=\sum_{\substack{\mathcal F\subseteq\mathcal E\\
                                 \mathcal F\ {\rm pairwise\ disjoint}}}
                         \prod_{E\in\mathcal F}(-t\rho_{|E|}).
\]
For the full family on \(j\) vertices denote it \(J_j(t)\). A matching with \(b_k\) edges of each size \(k\) has \(\frac{j!}{(j-\sum k b_k)!\prod_k (k!)^{b_k} b_k!}\) choices. Therefore \(J_j(t)=j!\,p_j(t\boldsymbol\alpha)\). The Shearer region for the intersection graph consists of weights for which all the induced-family polynomials (at \(t=1\)) are positive.

Along the nonnegative ray, at the first positive zero of any induced-family polynomial all those polynomials are nonnegative. The deletion identity
\[
 J_{\mathcal E\cup\{v\}}(t)=J_\mathcal E(t)-t\rho_{|v|}\,
                        J_{\mathcal E\setminus N(v)}(t),\qquad v\notin\mathcal E,
\]
propagates any zero at this first time to every superset, hence to the full family. The first time is indeed finite if there is an edge, because its one-edge polynomial vanishes; otherwise it is infinite. Thus \(\tau_d\) is exactly the first Shearer boundary along the ray. An inclusion-minimal zero family at this time has strictly negative derivative: the identity for the derivative is a negative sum over edges of positive weights times the polynomials of the proper families obtained by deleting the edge and its neighbors. This lets one find a **strictly** negative induced-family polynomial at some smaller-than-target parameter whenever \(\tau_d<1\).

Also, \(\tau_d>1\) is equivalent to \(p_j(\boldsymbol\alpha)>0\) for every \(j\le d\). The forward implication uses the induced edge families on \(j\) vertices. For the converse, the recurrence obtained by deciding whether a fixed last vertex lies in a selected edge is
\[
      J_j(t)=J_{j-1}(t)-t\sum_{k\le j}\binom{j-1}{k-1}\rho_k J_{j-k}(t).
\]
If all \(J_j(1)>0\) through \(d\), induction on \(j\) with \(u_j(t)=J_j(t)/J_{j-1}(t)\) gives \(u_j(t)\ge u_j(1)>0\) for \(0\le t\le1\): divide the recurrence by \(J_{j-1}\), and each subtracted product has denominator \(u_{j-k+1}\cdots u_{j-1}\), all at least their positive values at 1. Thus the full polynomial has no earlier zero. The same recurrence shows that after the first zero limiting coefficient, the next coefficient is strictly negative (if such a zero occurs at \(j\), some \(\rho_k>0\) with \(2\le k\le j\), and the corresponding \(J_{j+1-k}(1)>0\)). These facts justify exactly the cutoff in (1).

## 2. Upper bound via tensor subspaces on balanced colors

The external result we use is [He–Li–Sun–Zhang, *Quantum Lovász Local Lemma: Shearer's Bound Is Tight*, STOC 2019, arXiv Theorem 3.2](https://arxiv.org/pdf/1804.07055#page=7) and [Lemma 3.2](https://arxiv.org/pdf/1804.07055#page=8). In tensor-subspace language its existence assertion is as follows. Given an interaction family of subsets \(E\) of finitely many slots and rational relative dimensions \(r_E\in(0,1]\), there are suitable positive slot dimensions \(a_i\) and subspaces \(R_E\subseteq\bigotimes_{i\in E}K^{a_i}\) of relative dimension \(r_E\) such that the sum of their extensions to the full tensor product has codimension fraction \(J_{\mathrm{full}}(1)\) if all induced-family polynomials are positive, and codimension zero otherwise. The dependency graph here is the intersection graph of the slot subsets; it is the base graph of the incidence bipartite graph in their statement. We use only this finite-dimensional existence assertion, and not an algorithm or an asymptotic-in-slot-dimension theorem from that work. Their assertion over \(\mathbb C\) yields a witness over any infinite characteristic-zero field: the needed rank minor in matrices of spanning columns is a polynomial with integer coefficients, nonzero at the complex witness and hence not identically zero over \(K\). The columns can also be chosen independent in their specified dimensions by intersecting the corresponding nonempty opens.

For the test degree \(d\), choose positive rational \(r_k<\rho_k\) for the active degrees (only \(k\le d\) matter). In the case \(\tau_d>1\), take \(r_k\) approaching \(\rho_k\) from below, within the open Shearer region. If \(\tau_d=1\), approximate the ray from its interior, so the resulting full matching polynomial tends to zero. If \(\tau_d<1\), choose \(r_k<\rho_k\) close to a strictly outside point \(t\boldsymbol\rho\), with \(t<1\) as in §1, keeping some induced polynomial negative. We may choose all these relative dimensions at most one: in the interior the one-edge condition already holds, and for the outside choice take \(t\) just above the first boundary, capping at one if a single-edge threshold is first. More explicitly, if some target \(\rho_k>1\) and an outside point within the unit box is not available, degree-\(k\) generators already span the entire degree-\(k\) space eventually, giving zero in degree \(d\) directly. If all \(\rho_k\le1\), a strictly sub-target outside point is automatically inside the unit box.

Partition the \(n\) variables into a fixed number \(D\ge d\) of colors, with spaces \(V_i\) of balanced sizes \(n_i=n/D+O(1)\). For an active degree \(k\), kill every degree-\(k\) monomial with a repeated color, and in every squarefree \(k\)-color component \(\bigotimes_{i\in E}V_i\) impose a generic subspace of relations of dimension \(r_k\prod_{i\in E}n_i+O(n^{k-1})\), rounded up as needed below. No special generators of inactive degrees are needed. All degree-\(d\) monomials with a repeated color are killed, because such a monomial contains a degree-\(k\) submonomial with a repeated color for any one active \(k\le d\). If there is no active degree, \(\dim(S_n/I_n)_d/n^d\to1/d!\) already follows by the dimension bound on the \(o(n^k)\) generators' multiples, so this construction is only needed with a nonempty active list.

For each set of \(d\) colors the squarefree component is a tensor product, with relation subspaces precisely the extensions of the smaller active color-edge subspaces. To transfer the local witness from its fixed suitable dimensions \(a_1,\ldots,a_d\) to the present dimensions, let \(a\) be a common multiple of the \(a_j\). In the \(j\)-th slot of that \(d\)-set, use a core of dimension \(a\lfloor n_i/a\rfloor\), presented as \(K^{a_j}\otimes U_i\), and a remainder of dimension less than \(a\). Tensor each witness subspace with the unrestricted \(U\) factors in its own slots. The codimension fraction on the product of the cores is the same as in the witness. On each edge additionally kill all tensors in that edge involving a remainder in at least one of its slots. This costs \(O(n^{k-1})\) per edge and kills every full tensor sector with a remainder, since every slot of a full \(d\)-set belongs to an active edge. The rank required for that \(d\)-set is attained by padding each edge relation space to the specified dimension, choosing the implicit constants uniformly over the finitely many slots and \(d\)-sets. In particular, if the local codimension was zero, no remainder survives. Each \(d\)-set therefore defines a nonempty rank-open condition on its edge relation spaces. Their pullbacks to the full product of Grassmannians have a common \(K\)-point by irreducibility and density of the rational big cell. The dimensions are fixed before taking this intersection; the individual witnesses need not use the same subspaces.

The number of degree-\(k\) generators used, divided by \(n^k\), is
\[
        \frac1{k!}-(1-r_k)\frac{\binom Dk}{D^k}+o(1).
\]
The term \(1/k!-\binom Dk/D^k\) counts the discarded repeated-color monomials; the remaining term counts the edge relations. Because \(r_k< k!\alpha_k\), a sufficiently large fixed \(D\) makes these counts strictly below every active budget \(\alpha_k\) simultaneously. For large \(n\) pad with arbitrary further forms of all requested degrees, including inactive degrees. Ranks of the multiplication map into \(S_{n,d}\) are maximal generically, so the generic quotient has dimension at most that of the constructed quotient.

Summing the local bounds on the \(\binom Dd\) squarefree components proves
\[
 \limsup_n n^{-d}\dim_K(S_n/I_n)_d
             \ \le\ \frac{J_d(1;\mathbf r)}{d!}
\]
for the inside choices (the actual factor is \(\binom Dd/D^d\le1/d!\)). Taking \(\mathbf r\) to the target or to its first boundary gives the asserted upper coefficient. For \(\tau_d<1\) all components vanish exactly, establishing the stronger eventual-zero statement.

## 3. Lower bound by integrating the generator count

The only case needing a positive lower bound is \(\tau_d>1\). Write \(h_{n,d}(\mathbf s)\) for the generic dimension at generator counts \(\mathbf s\). If \(\mathbf b\) forms are appended, the drop in degree \(d\) is at most \(\sum_k b_k h_{n,d-k}(\mathbf s)\), because each appended form of degree \(k\) multiplies the preceding quotient in degree \(d-k\). This estimate applies to generic counts: choose the full ordered tuple in the intersection of the nonempty opens giving the generic values for both prefixes (and the relevant degrees).

For a fixed positive integer \(q\), add the generators from zero to the prescribed tuple in \(q\) batches, with prefix counts \(\lfloor j s_k(n)/q\rfloor\), \(0\le j\le q\), in each degree. On dividing the telescoped estimate by \(n^d\), using the upper bound already proved for the preceding prefix in degree \(d-k\), and taking a lower limit, we obtain
\[
 \liminf_n n^{-d} h_{n,d}(\mathbf s(n))
       \ \ge\ \frac1{d!}
          -\frac1q\sum_{j=0}^{q-1}\sum_{k\le d}\alpha_k
                                     p_{d-k}((j/q)\boldsymbol\alpha).
\]
Indeed all these lower-degree local profiles are inside the region, since their edge families are induced subfamilies on subsets of the \(d\) slots. Terms with \(\alpha_k=0\) contribute zero as the earlier quotients are bounded by the polynomial ring dimensions. Letting \(q\to\infty\) yields \(p_d(\boldsymbol\alpha)\): differentiation of the exponential defining the coefficients gives
\[
              \frac{d}{dt}p_d(t\boldsymbol\alpha)
                          =-\sum_{k\le d}\alpha_k p_{d-k}(t\boldsymbol\alpha),
              \qquad p_d(0)=1/d!.
\]
If \(\tau_d\le1\) the trivial zero lower bound was sufficient. This proves (1) without treating Fröberg's older lexicographic lower bound as coefficientwise.

For example, for quadrics alone at density \(\alpha=s_2(n)/n^2\), the fourth-degree profile before truncation is \(1/24-\alpha/2+\alpha^2/2\), and the normalized generic degree-four vanishing threshold is exactly
\[
                   \frac{1-\sqrt{2/3}}2.
\]
Above it, degree four vanishes for all sufficiently large \(n\); below it the degree-four dimension is positive of order \(n^4\). This concerns the threshold asymptotically in the number of variables, not the exact generic number of quadrics required at a fixed \(n\).
