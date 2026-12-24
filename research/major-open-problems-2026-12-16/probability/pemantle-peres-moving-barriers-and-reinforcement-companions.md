# Three companion consequences of the square-root capacity comparison

*Research draft. Independently checked; no external peer review.*

## Associated sibling environments and the unbiased reinforced walk

**Companion theorem.** In the [critical fair RWRE theorem](pemantle-peres-critical-rwre-exact-square-root-capacity.md), replace independence of all increments by independence of the vectors of outgoing increments at the different parent vertices. Assume each finite sibling vector is positively associated, and all its coordinates have the same fixed marginal law \(X\) of mean zero and finite positive variance. The same two-sided comparison holds:
\[
             \mathbb E[(1+R_\omega)^{-1}]\asymp_X \kappa(T),
 \qquad
 \kappa(T)=\operatorname{Cap}_{\sqrt{1+|\xi\wedge\eta|}}(\partial T).
\]
In particular, almost-sure transience is equivalent to positive capacity, and otherwise the walk is almost surely recurrent. This applies to every initial weight \(\alpha>0\) in the unbiased reinforced walk of [Pemantle–Peres (1995), §7, Theorem 7.1](https://arxiv.org/pdf/math/0404042#page=44), where the weight increases by one per **completed round trip**, not per single traversal. Their transience direction is prior; the new recurrence criterion replaces their zero-Hausdorff-measure sufficient condition by the exact zero-capacity condition.

## Why sibling association suffices

The conditional electrical representation is unchanged: \(B(v)=1+\sum_{o\ne w\preceq v}e^{-S(w)}\), edge retention probability \(B(\mathrm{parent}(v))/B(v)\) and path kernel \(B(\xi\wedge\eta)\). Auxiliary edge uniforms are independent conditional on the entire increment environment. Along a deterministic ray the increments are i.i.d. because each step uses a **different parent group**; thus all scalar soft-chain estimates and the harmonic scale \(h\) are unchanged.

At a compressed parent reveal the sibling groups at all parents in its length-\(k\) block **strictly before** the final level, and the auxiliary uniforms in the block. The joint vector of these labels is associated: independent juxtaposition preserves association (condition successively on the blocks), and the independent uniforms can be included as coordinates \(1-U\). Below the terminal vertices of this block the parent groups are unrevealed and disjoint. Thus the product of conditional failure factors is again bounded below by the product of their expectations, as each nonnegative factor decreases in the associated coordinates. The entire harmonic-scale comparison and the upper bound therefore apply with no change.

For the matching lower bound use the logarithmic positive-ray flow construction of the critical theorem. Its one-ray probabilities remain the same. In the equal-depth two-ray estimate, let \(j\) be the depth of the last common ancestor and \(y\ge0\) its height. When \(j\le N/2\) and \(N\ge4\), reveal the two first increments \(X_1,X_2\) on the different children of that ancestor. These may be dependent but their parent group was not used by the common prefix. On a surviving initial step the remaining nonnegative probability of either suffix is at most \(C(1+(y+X_i)_+)/\sqrt{N+1}\) by the one-ray bound; the two remaining subtrees are independent. By Cauchy–Schwarz and the common finite second moment,
\[
 \mathbb E[(1+(y+X_1)_+)(1+(y+X_2)_+)]\le C_X(1+y)^2 .
\]
This is exactly the required conditional bound from the independent case, and the near-diagonal case uses only the one-ray bound. The resistive energy argument now gives the same lower bound. Positive mean normalized conductance gives positive probability of transience; its indicator is a tail event of the independent parent groups, since a finite number of changes modifies all resistances by uniformly bounded multiplicative factors (the tree is locally finite). The zero-one law gives almost-sure transience.

## The exact round-trip model

In the walk of §7, the weight of an undirected edge after \(L(e)\) traversals is \(\alpha+\lfloor L(e)/2\rfloor\) (the original has \(\alpha=1\)). At a current vertex \(v\), deleting an incident edge splits the tree into two components. Its traversal count is twice the number of previous departures from \(v\) along that edge, plus one if the original root lies on the other side. The floor is therefore exactly the number of such departures. The departure choices at \(v\) are a Pólya urn with equal initial weights \(\alpha\), and the urn sequences can be sampled independently for distinct vertices.

Equivalently, by the classical Dirichlet mixture for a Pólya urn, assign independent \(\operatorname{Gamma}(\alpha,1)\) variables \(U_{v,w}\) to **ordered** adjacent pairs, and take transition probabilities proportional to \(U_{v,w}\) at \(v\). At every nonroot vertex \(v\) with parent \(v^-\), the increments on edges to its children are
\[
             X_{v,w}=\log U_{v,w}-\log U_{v,v^-}.
\]
At the root use an extra independent virtual denominator of the same gamma law, which only sets the global conductance scale and does not change transitions. This gives independent parent groups with a common marginal equal to the difference of two independent log-gamma variables, centered with finite nonzero variance. Each group is an increasing function of the independent variables \((\log U_{v,w})_w\) and \(-\log U_{v,v^-}\), so it is associated. The conductances \(e^{S(w)}\) produce the required transition ratios at every vertex, including the root. The theorem applies, and the annealed recurrence/transience conclusions agree with those of the reinforced walk. The usual undirected linear reinforcement that adds weight after **every** crossing is a different model and is not classified here.

## Moving lower barriers and finite energy of all witness laws

**Same-package consequences of the [bouncing-rays comparison](benjamini-pemantle-peres-bouncing-rays-finite-variance.md).** Use i.i.d. nondegenerate centered finite-variance increments on an arbitrary locally finite rooted tree and write \(\kappa(A)\) for the square-root-kernel capacity of a compact boundary set \(A\). For any deterministic nonnegative nondecreasing \(f\) with \(\sum_{n\ge1}n^{-3/2}f(n)<\infty\), and any fixed initial cushion \(x\ge0\), there is a constant \(C_{f,x,X}\), independent of the tree and \(A\), such that
\[
  \Pr(\exists\,\xi\in A:\ x+S(v_n)\ge-f(n)\ \forall n)
      \le C_{f,x,X}\kappa(A).                                         \tag{1}
\]
In particular, when \(\kappa(\partial T)=0\), almost surely every ray has \(S(v_n)<-f(n)\) infinitely often. Together with the old positive-capacity implication, this proves the arbitrary-tree alternative explicitly proposed in the [remark after Pemantle–Peres (1995), Theorem 2.2](https://arxiv.org/pdf/math/0404042#page=10). For example take an eventually increasing \(f(n)=\sqrt n/\log^2(n+e)\), with a harmless monotone modification at small \(n\), to obtain the proposed power dichotomy for all \(\epsilon>0\) on the same event.

Moreover, **every** measurable witness selection for this moving-barrier target, defined on its success event, has a distribution of finite energy in the reciprocal one-ray probability gauge. The same holds for the soft-retained-ray target of the [critical RWRE companion](pemantle-peres-critical-rwre-exact-square-root-capacity.md). This proves [Pemantle's survey, Conjecture 2](https://arxiv.org/pdf/math/0404100#page=26) for these targets, not for arbitrary target percolation.

### 1. Moving barriers in the concave comparison

Restrict the tree to the prefixes of \(A\); its boundary equals \(A\) by compactness. Use the fixed block length \(k\), harmonic renewal \(V\), and mesh \(a\) from the bouncing-rays proof. Put \(F_i=\lceil f(ki)\rceil\), using any nonnegative initial \(F_0\) consistent with monotonicity (define \(f(0)=0\) if necessary). Relax the original lower barrier throughout block \(i\) to the lower constant \(-F_{i+1}\) and put \(\delta_i=F_{i+1}-F_i\). A live compressed input state \(z\ge0\) relative to its current floor becomes \(z+\delta_i\) at the block start before adding increments. The strict descending renewal measure has uniformly bounded mass on unit intervals, as shown in the base proof. Thus
\[
                 0\le V(z+\delta_i)-V(z)\le C\delta_i
\]
for integer \(\delta_i\ge0\), with exact zero when \(\delta_i=0\). Put \(d_i=a\lceil C\delta_i/a\rceil\). These are lattice shifts, \(d_i\le(C+a)\delta_i\) for positive \(\delta_i\), and \(d_i=0\) otherwise.

Modify the comparison \(J\) at compressed time \(i\): add \(d_i\) to a live comparison state, then apply the same child-wise rounding and symmetric step; zero is already dead and never shifts. If \(g=Jf_w\) is the original increasing concave child expectation, its modified version is \(g(y+d_i)\) for \(y>0\), extended by zero at \(y=0\). This is still increasing concave: the shifted function is such up to its nonnegative right limit at zero, and lowering only its endpoint preserves concavity. Thus the finite-tree concavity recursion is unchanged. For each original block from live \(z\), the concave-test inequality bounds a child expectation by \(Jf_w(V(z+\delta_i))\), at most \(Jf_w(V(z)+d_i)\) by monotonicity. The same conditional block association applies, since the block floor is deterministic and original success increases in every revealed increment. Terminal live states have \(V\ge1\). Induction gives comparison after rounding the initial comparison height up to the lattice. This argument uses a deterministic shift before a transition **only on live states**, not any interpolated resurrection of zero.

On the lattice the comparison event is a simple symmetric walk constrained at time \(i\) above the integer lower bound \(1-j-\sum_{h<i}d_h/a\), where \(ja\) is its initial height and zero is killed. The absolute cushion in this lower bound is \(O_{f,x,X}(1+ f(ki))\), since the deterministic increments \(d_h/a\) telescope up to a fixed factor. This is again a nondecreasing cushion satisfying the summability condition. The one-ray survival probabilities \(p_i\) are at most \(C/\sqrt{i+1}\) by [Pemantle–Peres Theorem 3.2(II)](https://arxiv.org/pdf/math/0404042#page=11).

We justify the previous paper's Bernoulli upper comparison even for this moving lattice floor. At each time, the reachable live heights belong to one parity class, with deterministic changes of parity from the integer shifts. The killed transition at that time has two possible columns \(j+d_i/a\pm1>0\) in row \(j\). Two rows in a parity class separated by at least two have no inversely ordered pair of nonzero entries in distinct columns, so the kernel is TP2. The two-column matrix consisting of probabilities of surviving for two lengths \(r<s\) from a fixed starting time is TP2 in increasing starting height: at time \(r\) its columns are the constant one and the increasing \((s-r)\)-step continuation probability; multiply backwards by the \(r\) TP2 kernels, preserving TP2 by the \(2\times2\) Cauchy–Binet formula. Every live prefix extends by taking all future signs positive, since the floor only recedes, so these prefix events are the actual target projections. A prefix already killed has zero row. After fixing all earlier increments, varying the final prefix sign increases the start on the same parity class. These are precisely the cross-section minors in [Pemantle–Peres Theorem 4.6](https://arxiv.org/pdf/math/0404042#page=33). Uniform vertex labels with the increasing sign map may be used so the marginal-matched Bernoulli target is available at every threshold. Hence the compared survival is bounded by the independent Bernoulli model with marginal \(p_i\), which by Lyons's upper bound is at most constant times square-root capacity. The fixed-level compression preserves capacity up to \(\sqrt k\). The infinite event follows by König's lemma, proving (1).

If the root capacity is zero, every descendant subtree also has zero capacity, since embedding it shifts common depths by a finite constant. The translated threshold \(n\mapsto f(n+m)\) still satisfies the sum at each fixed \(m\). A ray with the inequality eventually would give a ray with it from the root of one such subtree, for some integer initial cushion at least as large as the original height there. Apply (1) and take the countable union over vertices and integer cushions. Positive-capacity escape is exactly the other direction of Theorem 2.2(i).

### 2. All witness distributions, not just some witness

Let \(\nu\) be the subprobability distribution of any measurable selected witnessing ray, on the event that there is one. For every compact \(A\) the event that the selected ray lies in \(A\) implies existence of a witness in \(A\). Thus \(\nu(A)\le C\kappa(A)\), by (1) or by the soft-killed comparison restricted to \(A\)'s prefix tree. Constants may depend on the target and increment law, but not on \(A\). For the moving lower barrier the one-ray probability is bounded above by \(C/\sqrt{n+1}\) by Theorem 3.2(II) and below by the flat nonnegative probability from Proposition 3.1 (a nonnegative fixed cushion only increases it). For the soft-killed model the one-ray bounds are (4) and (7) of that manuscript with \(A=1\). Therefore the reciprocal one-ray kernel in the conjecture is comparable to the square-root kernel.

For completeness the capacity domination yields finite energy by a finite-level argument. Put a unit stem before the root and a resistance \(r_i=\sqrt{1+i}-\sqrt i\) on every edge into level \(i\ge1\). Write \(r_0=1\) for the stem and \(\nu([v])\) for the mass of a cylinder. On the finite tree up to level \(N\) let
\[
 U_N(v)=\sum_{w\preceq v} r_{|w|}\nu([w]),\qquad
 I_N=\sum_{|v|\le N} r_{|v|}\nu([v])^2 .
\]
The starting endpoint of the stem has potential zero. \(I_N\) is the Dirichlet energy of \(U_N\), and the integral of its terminal cylinder values against \(\nu\) is also \(I_N\).

For each \(j\in\mathbb Z\), let \(E_j\) be the union of the level-\(N\) cylinders with \(U_N\ge2^j\), a compact set. Its infinite capacity is at most the capacity of the selected level vertices in the truncated network. A test voltage for the latter is \((U_N-2^{j-1})_+\wedge 2^{j-1}\), divided by \(2^{j-1}\), since it equals one there and zero at the stem start. Let \(D_j\) be the Dirichlet energy before division. On each edge the voltage differences before division are the lengths in disjoint dyadic intervals of a single interval of length \(U_N(v)-U_N(v^-)\). The sum of their squares is at most the square of this length, so \(\sum_j D_j\le I_N\). Layering the integral gives
\[
 \int U_N^2\,d\nu
 \le\sum_j 2^{2(j+1)}\nu(E_j)
 \le16C\sum_j D_j
 \le16C I_N .
\]
Consequently \(I_N^2=(\int U_N\,d\nu)^2\le16C\nu(\partial T)I_N\). These truncated energies increase to the full square-root energy, so it is finite. No independence of, or special rule for, the witness selection was needed.

