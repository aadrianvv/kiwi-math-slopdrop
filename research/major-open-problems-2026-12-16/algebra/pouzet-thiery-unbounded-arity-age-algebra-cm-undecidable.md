# Cohen–Macaulayness becomes undecidable for computably presented unbounded-arity age algebras

Companion to [the finite-template Cohen–Macaulay decision criterion](pouzet-thiery-finite-monomorphic-age-algebra-cohen-macaulay-decision.md) for [Pouzet–Thiéry's Problem 1.3](https://cdm.ucalgary.ca/article/download/69514/55829#page=4). Work over a characteristic-zero field.

**Theorem.** There is no uniform algorithm deciding whether the age algebra of a computably presented relational structure in a fixed unbounded-arity signature is Cohen–Macaulay, even when it is promised that the age algebra is finitely generated and the same three infinite minimal monomorphic parts are explicitly supplied. Each instance below has at most two nonempty predicates beyond a fixed unary and a fixed binary predicate. Their indices are not supplied.

Use three disjoint infinite cliques \(A,B,C\), encoded by a binary equivalence relation, and a unary predicate naming \(C\). In addition the signature has two distinct relation symbols \(P_h,Q_h\) of arity \(h+2\) for each \(h\ge1\). Given a machine, leave all of these empty unless its computation first halts at step \(h\). Then use just the two symbols at that \(h\): \(P_h\) holds on ordered tuples of distinct vertices with the first in \(A\), the second in \(B\), and the rest in \(C\); \(Q_h\) holds on ordered tuples of distinct vertices with the first in \(A\) and every remaining vertex in \(C\). This presentation is computable uniformly: on the predicate at index \(h\), simulate only \(h\) steps.

The three parts themselves are always monomorphic by within-part symmetry. They are the minimal parts: \(C\) is distinguished by its unary predicate, and a point of \(A\) and one of \(B\) are distinguished in the monomorphic-equivalence test by a second point of \(A\). The restrictions to any two parts are nonmonomorphic, even with no extra predicates, so the decomposition is hereditarily minimal. Finite generation also follows directly from the module calculation below.

Write \(x,y,z\) for the variables of \(A,B,C\), respectively. With no halt, isomorphism of induced structures preserves the count of \(C\) and the unordered pair of counts of \(A,B\). Thus the age algebra is \(S=k[x+y,xy,z]\). In the halting case, let \(c\) be the \(C\)-count. For \(c<h\) the extra predicates impose no constraints. For \(c=h\), they distinguish the roles of \(A,B\) exactly when both parts are present. For \(c\ge h+1\), \(Q_h\) distinguishes \(A\) whenever present; if \(A\) is empty and \(B\) nonempty, its swapped presentation has a nonempty \(Q_h\) and is not isomorphic. Thus two distinct swapped vectors are isomorphic exactly when
\[
 c<h,\qquad\text{or}\qquad c=h\text{ and one of the first two counts is zero}.
\]
There are no other identifications by the equivalence classes and the name of \(C\).

The factorial coefficient convention for the age algebra does not change these equality constraints, since a swap preserves the exponent factorial product. Split the polynomial ring into the symmetric and antisymmetric eigenspaces of exchanging \(x,y\):
\[
 k[x,y,z]=S\oplus (x-y)S.
\]
The symmetric summand is unrestricted. In the antisymmetric summand, the coefficients with \(z\)-degree below \(h\) must vanish, and the coefficient at degree \(h\) must be divisible by \(xy\). Since \(x-y\) is coprime to \(xy\), the resulting age ring is exactly the finite \(S\)-module
\[
 R=S\oplus(x-y)z^h(xy,z)S.
\]
It has rank two over \(S\) but needs three generators at the homogeneous parameter ideal \((x+y,xy,z)\): the rank-one ideal \((xy,z)\) needs two. Thus it is not free over the homogeneous parameter ring and is not Cohen–Macaulay, whereas the no-halt ring \(S\) is Cohen–Macaulay. A decision algorithm under the promised hypotheses would decide first halting (equivalently nonhalting), which is impossible. This does not preclude an infinitary combinatorial characterization; it shows why an effective arity bound or an explicit finite-template envelope is essential to uniform decidability.