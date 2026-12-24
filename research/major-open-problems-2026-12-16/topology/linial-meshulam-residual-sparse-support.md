# Large edge supports are still necessary after integral portable elimination

**Theorem.** Fix \(c\ge39/10\) and a positive integer \(K\). In \(Y_3(n,c/n)\), let \(P\) be the union of any collection of whole acyclic components of the incidence graph of \(P_K\) (using all actually present top faces touching \(P_K\)). Delete its rows and the present columns touching them, leaving the integer matrix \(A'\). With high probability, simultaneously for all these choices of whole components, all odd primes, and after deleting any one further column of \(A'\) or none, every mod-\(p\) row functional detecting torsion in that remaining matrix cokernel has an edge contained in more than \(n/500\) of its supporting triangles. The statement also holds simultaneously after restricting to an arbitrary subset of the retained rows (replace the cokernel by that of the restricted columns); the proof only uses the rows in the detecting support. This concerns the *actual* reduced matrix, not an independently thinned approximation. It does not show odd vanishing at constant density.

A row functional detects torsion if it vanishes on the selected matrix's columns modulo \(p\) and has a nonzero value on an integral torsion class in its cokernel. Acyclic portable components are integrally removable by the leaf pivots in the [portable-elimination note](linial-meshulam-portable-elimination.md). This proof allows any number of rows in each acyclic component; no bounded-component count is needed.

## 1. Sparse supports with portable exceptions to singleton prohibitions

By uniform codegree concentration for the fixed local \(P_K\) mask, with high probability every edge lies in at most \(.0285 n\) of its triangles. Indeed the Poisson size-\(K\) probability is at most \(t_c\le .028\) for \(c\ge3.90\): at \(x=.028\) the map \(x\mapsto e^{-3.90(1-x)^3}\) is at most \(x\). For the numerical inequality the first ten terms \(\sum_{j=0}^9(3.90(1-.028)^3)^j/j!\) already exceed \(1/.028\). Throughout count valid certificates only on the stated codegree event, without conditioning Bernoulli probabilities on that event.

Fix a deterministic triangle set \(S\) of cardinality \(s\) and maximum edge codegree \(\Delta_S\le n/500\), and any prescribed set \(B\) of top faces having at least two \(S\)-facets. Write \(\mathcal D\) for the set of possible tetrahedra with exactly one \(S\)-facet. Its size satisfies
\[
      |\mathcal D|\ \ge\ ns(1-3/n-3\Delta_S/n).                 \tag{1}
\]
Suppose a valid reduced support \(S\) has all of \(B\) retained sampled columns, and thus \(S\cap P=\varnothing\), while every sampled member of \(\mathcal D\) is either removed by meeting \(P\) or is the (optional) one arbitrary clean deletion. The following joint upper bound, allowing unspecified adaptive \(P\), holds for all large \(n\), with \(u=c/n\), \(y=.07\), and \(\theta=3y^2+y^3=.015043\):
\[
 u^{|B|}\left(1+|\mathcal D|\frac{u}{1-u}\right)
                 (1-u+u\theta)^{|\mathcal D|}.                 \tag{2}
\]
The factor in parentheses can be replaced by 1 when no further column is deleted. This is a joint counting bound, not an assertion of independence between sampled columns after reduction.

To prove (2), each sampled member of \(\mathcal D\) meeting \(P\) belongs to one of the removed portable components. Any sampled top touching \(P\) has at least two \(P\) facets: re-root a size-\(K\) witness and use the fact that a whole component was selected. Every such top touches just one \(P\)-component. For each distinct removed component used by \(\mathcal D\), pick one of its sampled \(\mathcal D\) members as primary. This primary has \(k=2\) or 3 portable rows, none equal to its unique \(S\)-row. Removing the primary node splits the component tree into \(k\) rooted alternating subtrees based at exactly those rows. This code includes **all** top nodes of the component. Any other sampled \(\mathcal D\) member using it is already included, so it need not, and must not, be counted as an independently sampled second witness.

Let \(U\) denote the union of the portable rows in the selected component trees, and \(W\) all their present nodes of top dimension (including primaries). Across valid codes the trees and their row sets are disjoint, and \(W\) is disjoint from \(B\). Any potential tetrahedron meeting \(U\) once is absent, by whole-component selection and the two-portable-row property of each touched present column. For the probability bound count only the singleton-\(U\) faces with no \(S\)-facet to make their absence requirements disjoint from \(\mathcal D\). There are at least
\[
 |U|\,n(1-3/n-3\Delta_P/n-3\Delta_S/n)
\]
of them, where \(\Delta_P=.0285n\) is the upper codegree of the full portable mask. The usual pair-incidence bound loses at most \(3\Delta_P\) per \(U\)-row from counting singletons. Since a \(U\)-row is not in \(S\), each \(S\)-facet of a tetrahedron containing it shares one of its three edges and can cost at most \(3\Delta_S\) choices in total. These absence requirements do not overlap \(B\) (which has no \(P\)-facet) or \(W\); inconsistent codes are not needed.

For a fixed code the exact present set in \(\mathcal D\) is \(W\cap\mathcal D\), together with at most one optional exception. Factoring out the full \((1-u)^{|\mathcal D|}\) cost, each sampled \(W\)-face in \(\mathcal D\) has weight \(u/(1-u)\), and a \(W\)-face outside has weight \(u\le u/(1-u)\). The optional extra exception is distinct from \(W\cup B\); sum its choice at cost at most \(1+|\mathcal D|u/(1-u)\). This yields an independent \((c/n)^{|B|}\) factor for \(B\), and the singleton-\(U\) absences give weight at most \(x^{|U|}\), where
\[
           x=e^{-c(1-3/n-3(.0285)-3/500)} .
\]
For a rooted subtree at a specified row, sum over fourth-vertex choices and unordered witness branches as in the [sparse-support enumeration](linial-meshulam-sparse-support-barrier.md). With \(C=c/(1-c/n)\) the generating function for these positive weights is \(F_C(z)=z\exp[C((1+F_C(z))^3-1)]\). This overcounts by allowing arbitrary fourth-vertex labels and ignoring all overlap restrictions when summing valid codes. In particular
\[
                           F_C(x)\le y=.07.
\]
To see this, \(\log(1/y)<2.66\), \((1+y)^3-1=.225043\), and \(3.90(1-3(.0285)-3/500-.225043)=2.6654823>2.66\). Thus for large \(n\) at fixed \(c\), \(x\le y e^{-C((1+y)^3-1)}\); iteration from zero gives the inequality. The bound \(\log(100/7)<2.66\) follows, for example, by the first 12 terms of the exponential series at \(2.66\).

Pay \(u/(1-u)\) for each primary, with at most \(\binom3k\) choices of its \(k\) portable children. The product of its subtree sums is thus bounded by \(u\theta/(1-u)\). Different primaries are distinct; choose their unordered subset of \(\mathcal D\), and multiply the subtree weights. The tree representation maintains the factorials on unordered top children since their labels are distinct in every valid tree. All vertex labels, overlaps and additional known zeros may be ignored in the summation after the probability factorizations for valid codes. This gives
\[
 (1-u)^{|\mathcal D|}\sum_j\binom{|\mathcal D|}{j}
             \left(\frac{u\theta}{1-u}\right)^j
             =(1-u+u\theta)^{|\mathcal D|},
\]
proving (2).

## 2. Four-mark argument on the reduced matrix itself

If there is a detector with support codegree at most \(n/500\) in the asserted reduced matrix, take a smaller actual detector (same torsion class) supported on a minimal subset \(S\). Its rows are connected by retained sampled columns, and the column restrictions to \(S\) have full rational row rank. Otherwise a disconnected component alone still detects the class, or a primitive integral row-null vector supported on \(S\) can be subtracted modulo \(p\) to shrink \(S\) without changing the torsion evaluation. A supporting integral null vector on \(S\) extends by zero to all other residual rows and therefore evaluates to zero on every torsion class.

Choose the retained alternating tree, of \(t\le s-1\) columns, finding all \(S\)-rows, then a set of \(j\) extra columns to reach full rational rank on the selected rows. Each chosen column meets \(S\) at least twice and uses only vertices of \(S\). The selected relative matrix has odd torsion and is connected along its private rows; the [intrinsic dimension-three obstruction](linial-meshulam-intrinsic-3d-odd-barrier.md) implies \(t+j>|V(S)|\). In a tree code where \(h\) fourth-vertex choices reuse a label, \(|V(S)|=3+t-h\), so \(h+j\ge4\). Thus there is \(0\le k\le4\) for which at least \(k\) tree steps reuse labels and \(4-k\) extra columns are present. Mark \(k\) repeats and \(4-k\) distinct extra columns. The marked and all tree columns form \(B\); no requirement on the unmarked extra columns is needed.

In the upper bound for these codes, charge \(n^3\) for the root, \(t^k((s+3)/n)^k\) relative to unrestricted tree weights for old labels, and \((cs(s+2)/n)^{4-k}\) for the chosen additional old-vertex face presences. This last term uses the \(u^{|B|}\) factor of (2) for the additional \(4-k\) faces. These are precisely the four marks of the [sparse-support proof](linial-meshulam-sparse-support-barrier.md), and cost \(n^{-1}\) after the root's \(n^3\). The unrestricted tree weights use \(F_c\), not \(F_C\), since the witness faces in \(B\) are disjoint from \(\mathcal D\). By (1)–(2) the residual avoidance weight is at most
\[
              \exp[-c(1-\theta)(1-3/n-3/500)s].
\]
The optional clean-deletion factor is \(O_c(1+s)\), since \(|\mathcal D|\le ns\). Use \(F_c\)'s coefficient bound at \(y=.07\). The exponent per row is at most
\[
 \log(1/y)+c\left[(1+y)^3-1-(1-\theta)(1-3/n-3/500)\right],
\]
which is \(<-.25\) at all large \(n\) and \(c\ge3.90\) (use \(\log(1/y)<2.66\) and \(3.90[(1-\theta)(1-.006)-.225043]>2.94\)). The total probability of any detector certificate of size \(s\) on the good codegree event is therefore at most \(C_c n^{-1}(s+3)^9 e^{-.25s}\), simultaneously over all odd primes, all removed tree components and the optional extra column. Summing over \(s\ge1\) and adding the \(o(1)\) codegree failure proves the theorem.

**Remaining scope.** This guarantees a heavy edge in the *retained* support. To use uniform frozen shadow localization for every detector, a stronger heavy-vertex statement is needed for this reduced matrix (or a way to control retained heavy edges by a dedicated signed link argument). The present proof does not claim that generic clean-link constraints retain independence after choosing the portable mask.
