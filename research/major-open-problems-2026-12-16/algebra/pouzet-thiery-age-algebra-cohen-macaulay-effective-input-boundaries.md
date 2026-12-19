# Effective input boundaries for the finite-monomorphic Cohen–Macaulay test

Companion to [the finite-template theorem](pouzet-thiery-finite-monomorphic-age-algebra-cohen-macaulay-decision.md) for [Pouzet–Thiéry (Part II, journal version 2022), Problem 1.3](https://cdm.ucalgary.ca/article/download/69514/55829#page=4). Work in characteristic zero. The effective input distinction is not merely bounded versus unbounded arity.

**Theorem.** From a computable presentation in a finite signature, with a promised finite monomorphic decomposition whose block memberships and capacities are supplied, a finite ordered template can be found effectively. Both forms of omitted data below lead to undecidability of Cohen–Macaulayness, even with computable minimal block memberships supplied and finite generation promised:
1. a fixed countably infinite unary/binary signature, with all block capacities supplied, and at most one nonempty predicate beyond fixed unary/binary data (its index is not supplied);
2. a fixed finite unary/binary signature, when capacities are not supplied.

Here a computable presentation provides a decision procedure for the relations on named vertices of \(\mathbb N\). Supplied block memberships are an additional procedure returning the finite block label of every vertex, not additional relational predicates. Supplied capacities are the exact cardinality of each block, with a symbol for infinity.

## 1. Retrieving the template when both kinds of data are supplied

Fix the finite signature and the supplied capacities. Use the membership procedure to enumerate all vertices of every finite block and label them as individual finite anchors. There are finitely many candidate ordered block tables with these anchors and the named infinite blocks: for each relation and equality-and-within-colour-order pattern, choose a truth value. At least one candidate is correct on all finite count vectors by the product-Ramsey existence proof of the main theorem, keeping these anchors.

For each pair of candidates, decide whether they give isomorphic reducts at *every* common count vector, by the Presburger isomorphism test of the main theorem. That test works between two template tables, comparing each sample relation in its own table. When two count-to-type maps differ, find one witness count vector by integer enumeration or Presburger witness extraction. At that vector, query the actual computable presentation: take the indicated anchors and the first requested number of vertices of each infinite block. Test which candidate finite structures at that vector are isomorphic to the result. After the finitely many witness tests, the remaining candidates are all equivalent on every count vector and include a correct one. Choose any. Thus in this supplied-data model the main decision theorem does not require the table as an extra input.

## 2. Known capacities do not cure an infinite signature

Use three known infinite blocks \(A,B,C\), with a binary equivalence relation \(E\) identifying their cliques and a unary predicate naming \(C\). In addition the fixed signature has binary predicates \(P_h\), \(h=1,2,\ldots\). Given a machine, treat first halting as occurring at step \(h\ge1\) if it occurs at all. Make \(P_h=A\times(B\cup C)\) exactly when the machine first halts at step \(h\), and otherwise empty. This is a uniform computable presentation, deciding a query at index \(h\) using only \(h\) steps. The known three blocks and their capacities never change. They are minimal (a second point of \(A\) distinguishes \(A\) from \(B\), and \(C\) is named) and hereditarily minimal (every pair of infinite blocks has nonmonomorphic union).

Write \(x,y,z\) for the variables of \(A,B,C\), and \(S=k[s,p,z]\) with \(s=x+y,\ p=xy\). With no halt, types identify precisely swapped \(A,B\)-counts, and the age algebra is \(S\). With a halt the activated predicate distinguishes the roles of \(A,B\) if both are present, or whenever \(C\) is present and the two swapped vectors differ: an \(A\)-point can have an outgoing pair to \(C\), and a \(B\)-point cannot. With no \(C\) and at most one of \(A,B\) present, no new relation occurs. There are no other identifications, by \(E\) and the name of \(C\).

The type-coefficient normalization uses \(x^a y^b z^c/(a!b!c!)\); swaps preserve this factorial, so their equality constraints are unchanged in ordinary polynomial coefficients. Decompose \(k[x,y,z]=S\oplus(x-y)S\). The symmetric component is unrestricted; the antisymmetric component can use only monomials with a \(z\)-factor or with both an \(x\)- and a \(y\)-factor. By coprimality of \(x-y\) and \(xy\) and by reducing modulo \(z\), this gives precisely
\[
 R=S\oplus(x-y)(p,z)S.
\]
It is finite over \(S\), of rank two, but needs three homogeneous parameter-module generators: the ideal \((p,z)\) needs two. Thus it is not Cohen–Macaulay (equivalently it is not free over this homogeneous parameter ring). The two outcomes decide halting although all capacities are known. The unbounded-arity version with only the predicates on \((A,B,C^h)\) and \((A,C^{h+1})\) active at the first halt is equally valid; it gives \(S\oplus(x-y)z^h(p,z)S\). The infinite binary version above shows that high arity itself is unnecessary.

## 3. A finite signature does not cure missing capacities

Fix a binary equivalence relation \(E\), unary predicates naming \(V,W\), and a directed binary relation \(P=A\times(V\cup W)\). Use four blocks \(A,B,V,W\). In a fixed effective enumeration, include infinitely many permanent points of each of \(A,B\), one permanent point of each of \(V,W\), and two streams of candidate vertices indexed by \(t\ge1\). Place the first stream's point at \(t\) in \(V\) and the second in \(W\) if the machine has halted by step \(t\); otherwise place both in \(A\). Membership and all fixed-signature relation queries are computable by bounded simulation. Both outcomes have these same four nonempty minimal monomorphic blocks with supplied membership procedure. Their capacities are \(A,B\) infinite and \(V,W\) either both one or both infinite. Hereditary minimality holds in either case: \(A,B\) form two distinguishable cliques on their union, and the other blocks have unary names.

Write \(v,w\) for the variables of the two named blocks. At zero \(V,W\)-counts, the sole type identifications are swaps of \(A,B\); at any positive named count, the relation distinguishes \(A\) from \(B\), including the case that only one is present. If there is no halt, the age algebra in \(k[x,y,v,w]/(v^2,w^2)\) is therefore
\[
  k[s,p]\ \oplus\ v\,k[x,y]\ \oplus\ w\,k[x,y]\ \oplus\ vw\,k[x,y].
\]
This is free and finite over the homogeneous parameter ring \(k[s,p]\) (the two-variable polynomial ring is free with basis \(1,x-y\) over it), hence Cohen–Macaulay. If there is a halt, both named variables are untruncated and for \(S'=k[s,p,v,w]\) the same type calculation gives
\[
 R'=S'\oplus(x-y)(v,w)S'.
\]
Again the finite parameter module has rank two and needs three generators, so it is not Cohen–Macaulay. This decides halting under the fixed finite signature if the capacities can be recovered or bypassed uniformly. It does not contradict §1, where the capacities are explicitly supplied.