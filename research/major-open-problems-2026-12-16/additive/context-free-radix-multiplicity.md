# Exact computable logarithmic representation exponents for sparse context-free radix sets

Independent proof audit passed. Research companion to *The Erdős–Turán obstruction for every context-free radix set*. This part concerns the maximum at a bounded sum, not a count restricted by the largest operand.

Fix integers \(b\ge2\) and \(h\ge2\). For \(A\subseteq\mathbb N_0\) whose canonical base-\(b\) expansion language \(L\) is context-free, write \(r_h(n)\) for the unordered multiset count of \(h\)-term representations of \(n\), with repetition allowed, and
\[
  M_h(X)=\max_{0\le n\le X}r_h(n).
\]
**Theorem.** From a grammar for \(L\) and \(h\), exactly one of the following cases is effectively recognized:
1. \(A=\varnothing\): \(M_h\equiv0\).
2. \(A\ne\varnothing\) and \(L\) is bounded as a language. One can compute an integer \(d\ge0\), depending on the language and \(h\), such that
   \[
        M_h(X)=\Theta((1+\log X)^d)\quad(X\longrightarrow\infty).
   \]
3. \(L\) is not bounded. One can compute \(\delta>0\) and a two-block context certificate such that \(M_h(X)\gg X^\delta\) for all large \(X\).

In particular, boundedness of the unconstrained representation function \(r_h\) is decidable for every context-free radix language. In case 2 it holds exactly for \(d=0\). No exact growth exponent is asserted in case 3. Empty input and grammars with extraneous noncanonical words can be treated by intersecting with the regular canonical numeral language first.

## 1. Effective split and a unique coordinate system

Decide emptiness first. For a nonempty language there is a simple two-search procedure, without requiring the efficient version of the classical boundedness test. One search enumerates finite lists of nonempty words and tests \(L\subseteq w_1^*\cdots w_D^*\) by intersection with a regular complement and context-free emptiness. The other discards unproductive and then unreachable grammar material, and enumerates terminal self-context pairs of each remaining variable, stopping upon finding noncommuting left or right words. One of the searches succeeds: the standalone theorem proves that if no witness exists the language is bounded, and that any witness yields nonboundedness and the desired positive lower power. Terminal embeddings and centers for a useful variable are found by enumerating their finite derivations.

In the first case fix the resulting cover and set \(\Phi(e)=w_1^{e_1}\cdots w_D^{e_D}\) for \(e=(e_i)\in\mathbb N_0^D\). The set \(E=\{e:\Phi(e)\in L\}\) is effectively semilinear: introduce ordered block letters \(x_1,\ldots,x_D\), take the inverse image of \(L\) under \(x_i\mapsto w_i\) and intersect it with \(x_1^*\cdots x_D^*\); apply the effective Parikh theorem. Within each set of parameters giving the same literal word, select the lexicographically least vector. These fibers are finite since \(w_i\ne\epsilon\). The equality relation \(\Phi(e)=\Phi(e')\) is effectively semilinear by the elementary finite-state construction in §2, so the set \(U\subseteq E\) of selected vectors is effectively semilinear by projection and complement in Presburger arithmetic. Every member of \(A\) now has exactly one vector in \(U\). Denote its integer value by \(\nu(e)\); this map need not itself be Presburger-definable.

## 2. Equality of h-sums gives a semilinear relation

An automaton reading one tape least significant digit first can generate the reverse blocks \(w_D^{\rm rev},\dots,w_1^{\rm rev}\) in that order. Its states track the current block type and position in it; it can complete a block and repeat it, or move to the next type, skipping unused types by epsilon transitions. Attach a formal transition weight \(1\) in coordinate \(i\) on each completion of block \(i\), and zero on other transitions. In a product of two such tapes, enforce equal output digits at every synchronized step, ending the tapes at the same time and allowing no padding. Its accepting paths yield, by summing transition weights, precisely the literal equality relation from §1. The path language over the finite alphabet of transitions is regular, so its Parikh image, followed by this linear map, is effective semilinear. This includes unequal decompositions of the same word, as required.

For sum equality make a product of \(2h\) such tapes, now allowing each to output arbitrary high-end zero padding after completing all its digit blocks. These padding transitions carry no exponent weight. The tapes all emit one digit each at every digit step, and there is a single common stopping length; type-skipping epsilon moves between steps are allowed. If \(d_j\) is the sum of the \(h\) left digits minus the sum of the \(h\) right digits at position \(j\), start signed carry \(c_0=0\), require \(b\mid(c_j+d_j)\), and update \(c_{j+1}=(c_j+d_j)/b\). Demand final carry zero and accept only when all tapes have finished their actual blocks. The bound \(|d_j|\le h(b-1)\) ensures \(|c_j|\le h\), so the state space is finite. The transition rule checks exactly equality of values, since
\[
        b^k c_k=\sum_{j<k}b^j d_j.
\]
Conversely, an equality has such a path at any common padding length at least that of all actual expansions: each partial weighted sum must be divisible by the corresponding power of \(b\) because the total difference is zero. Arbitrarily many accepting padded paths do not change the set of weight vectors.

Sum the transition weights as before and intersect with the effective semilinear set \(U^{2h}\). This yields an effective semilinear relation
\[
 R=\{(a,y)\in U^{h}\times U^{h}:\ \textstyle\sum_i \nu(a_i)=\sum_i \nu(y_i)\}
     \subseteq \mathbb N_0^{2hD}.
\]
It is deliberately a relation between one anchor representation and another: no semilinear parametrization of the numeral for the common sum is needed. The fiber \(R_a\) is finite and has cardinality equal to the **ordered** \(h\)-term representation count at the value \(\sum_i\nu(a_i)\). Ordered and unordered counts differ by a factor at most \(h!\).

## 3. Fiber dimensions give the exponent

Write \(R\) as a finite union of linear sets \(L_\alpha=v_{\alpha,0}+\sum_j \mathbb N_0 v_{\alpha,j}\), omitting zero periods. Let \(\pi\) be projection onto the anchor coordinates, and \(V_\alpha=\operatorname{span}_{\mathbb Q}\{v_{\alpha,j}:j\ge1\}\). Define
\[
 d_\alpha=\dim(V_\alpha\cap\ker\pi)
         =\operatorname{rank}(v_{\alpha,1},\ldots)
           -\operatorname{rank}(\pi v_{\alpha,1},\ldots),\qquad
 d=\max_\alpha d_\alpha .
\]
There are no nonzero periods with \(\pi v_{\alpha,j}=0\), since that would produce an infinite \(R_a\) in the piece. Every period is nonnegative integral. Thus at any anchor with coordinates bounded by \(m\), all the coordinates of a coefficient vector representing a point of that linear piece are \(O(m+1)\): for each period some anchor coordinate increases by at least 1 for every use. The resulting points in the fiber lie in an affine \(d_\alpha\)-dimensional subspace and have coordinate sizes \(O(m+1)\). Some \(d_\alpha\) of the output coordinates project injectively on this subspace (choose a nonsingular coordinate minor of a basis for its direction space). Its lattice-point count is therefore \(O((1+m)^{d_\alpha})\). Sum over pieces.

If a nonnegative sum \(n\le X\) has any representation, choose an anchor representation of \(n\). Every operand is at most \(X\), so its canonical radix length, and consequently every exponent coordinate, is \(O(1+\log X)\). The preceding estimate proves the desired upper bound at a **sum** threshold. Zero and unrepresented sums do not create exceptions.

For a matching lower bound choose a maximizing piece. Let \(P\) denote its period matrix. The linear map \(P\) sends \(\ker(\pi P)\) onto \(V_\alpha\cap\ker\pi\), over the rationals. Choose integer vectors \(q_1,\ldots,q_d\in\ker(\pi P)\) whose images under \(P\) are independent; take rational preimages of a basis and clear denominators. In the coefficient space of this piece, put every coefficient initially equal to \(m\). Then vary it by \(\sum_{\ell=1}^d j_\ell q_\ell\) for \(0\le j_\ell\le\eta m\), with a fixed small \(\eta>0\) guaranteeing every coefficient remains nonnegative. All resulting points have the same anchor and are distinct, giving \(\gg(m+1)^d\) points; for \(d=0\) simply use one point. The anchor coordinates are \(O(1+m)\), hence the common \(h\)-sum is at most \(h b^{C(1+m)}\) for a fixed \(C\). Choose \(m\) growing proportionally to \(\log X\) with this last bound at most \(X\). This proves the matching lower bound at all sufficiently large \(X\). If the maximizing piece has no periods then \(d=0\) and any fixed represented sum already suffices.

## Prior and scope

The constituent tools here are classical: [Parikh's theorem](https://doi.org/10.1145/321356.321364), the effective semilinear/Presburger equivalence, and finite carries in radix addition. [Bell, Hare and Shallit](https://doi.org/10.1090/bproc/37) §§5,7 treat automatic representation functions and discuss why their finite-basis-order criterion does not extend to context-free sets. The claimed combination is the exact computable logarithmic exponent for every bounded context-free digit language and a boundedness decision for arbitrary context-free digit languages, not a new semilinear-set theorem. Targeted searches did not locate this formulation; priority is provisional. No claim is made here about deciding whether \(A\) is a basis, or about eventual constancy of \(r_h\).
