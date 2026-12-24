# A well-quasi-ordered lattice whose ideal height is not attained by a chain

[Chakir–Pouzet, *A characterization of well-founded algebraic lattices*, Contributions to Discrete Mathematics 13 (2018), printed p. 38, Problem 1.7](https://cdm.ucalgary.ca/article/download/62549/46814/178758#page=4), first circulated as [arXiv:0812.2300 (2008)](https://arxiv.org/abs/0812.2300), ask whether the ideal lattice \(J(P)\) of a well-quasi-ordered join-semilattice \(P\) necessarily contains a chain of its full ordinal height. The answer is **no**, already when \(P\) is a countable lattice with finite principal ideals that embeds, with its zero and joins, into \(([\omega]^{<\omega},\cup)\).

We use their convention: ideals are nonempty directed lower sets; the rank of an ideal is \(\rho(I)=\sup_{J\subsetneq I}(\rho(J)+1)\), and \(h(J(P))=\rho(P)+1\). The example has
\[
  \rho(P)=\omega\cdot2,\qquad h(J(P))=\omega\cdot2+1;
\]
it has chains of order type \(\omega+n\) for every finite \(n\), but no chain even of type \(\omega\cdot2\). This is the least possible height at which their question can fail. The mechanism is a Rado-style escape coordinate, with a finite stack of parallel compact chains in each row. This is not a counterexample to the de Jongh–Parikh theorem for *all lower sets*, which the authors distinguish just before their question. Searches under the exact numbered question, ideal heights, later work of the authors and Rado-style semilattices did not locate this counterexample.

## 1. The compact lattice

Take a chain \(a_0<a_1<\cdots\) and for each integer \(i\ge1\) a disjoint row
\[
  R_i=\{(i,n,k): n\in\mathbb N,\ 0\le k<i\},
\]
ordered within the row by the product order on \((n,k)\). An element \(x=(i,n,k)\) has row index \(i\) and escape coordinate \(e(x)=i+1+n\). For different rows and between a row and the chain, impose exactly these comparisons:
\[
 x\le y\quad\Longleftrightarrow\quad e(x)<j
   \quad(x\in R_i,\ y\in R_j,\ i\ne j);
 \qquad
 x\le a_m\ \Longleftrightarrow\ e(x)\le m;
 \qquad
 a_m\le x\ \Longleftrightarrow\ m<i .
\]
This is a partial order: cross-row comparison increases the row index and the escape coordinate strictly; within a row the escape coordinate is nondecreasing. The displayed rules also give transitivity through the chain, since \(e(x)\le m<j\) implies \(x\le y\in R_j\), and \(m<i<e(x)\le n\) implies \(a_m\le a_n\).

The least element is \(a_0\). Comparable elements join to the larger one. Within a row the join is the coordinatewise maximum, whose escape coordinate is the maximum of the two; thus it lies below any common upper bound in another row or on the chain. For incomparable elements in distinct rows, the join is \(a_{\max(e(x),e(y))}\): no common row upper bound lies in either row, and any other common row upper bound has index strictly above both escape coordinates. For incomparable \(x\in R_i\) and \(a_m\) we have \(i\le m<e(x)\), and their join is \(a_{e(x)}\), by the same upper-bound check.

Each principal ideal is finite: the chain elements below a row element have labels \(<i\), its same-row rectangle is finite, and other predecessors have escape coordinate \(<i\); below \(a_m\) only the finitely many row elements of escape coordinate \(\le m\) occur. Thus finite joins also give binary meets: the nonempty set of common lower bounds is finite and closed under join. The order is wqo. An infinite sequence uses the chain infinitely often, or some fixed row infinitely often, or has unbounded row indices. The first two cases have an increasing pair by the natural-number order and the finite second coordinate. In the last case a later row index can be taken larger than the escape coordinate of a fixed earlier row element.

For the union representation, partition a countable ground set into disjoint nonempty ordered blocks \(B_i\) of size \(i\), \(i\ge1\), and set \(A_m=\bigcup_{1\le i\le m}B_i\), with \(A_0=\varnothing\). Map \(a_m\) to \(A_m\), and \(x=(i,n,k)\) to the set \(A_{e(x)}\) with the block \(B_i\) replaced by its first \(k\) tags. Every row point misses at least one tag of its own block, and includes all tags of its final block \(B_{e(x)}\). These facts give exactly the displayed inclusion rules and distinguish the points. Within a row union takes the two coordinatewise maxima. For incomparable row points with \(i<j\) and \(e(x)\ge j\), the lower-index row set contains all of \(B_j\), and the higher-index row set contains all of \(B_i\); thus union fills the missing tags and equals \(A_{\max(e(x),e(y))}\). An incomparable spine set likewise fills the missing tags of the row set. This realizes all the joins above.

## 2. Every proper ideal and its exact rank

An ideal containing chain elements of unbounded label is \(P\). Otherwise its largest chain element is \(a_m\). Any extra element beyond \(\downarrow a_m\) has \(e(x)>m\). Its row index is at most \(m+1\), or else \(a_{m+1}\le x\). It cannot have row index \(i\le m\), since then \(x\) and \(a_m\) are incomparable and their join is \(a_{e(x)}>a_m\). Thus every extra element belongs to \(R_{m+1}\), and its entire lower set outside that row is already below \(a_m\).

It follows that the proper ideals are exactly \(\downarrow a_m\), or \(\downarrow a_{i-1}\cup D\) for some nonempty ideal \(D\) of \(R_i\). A nonempty lower set in \(R_i\) is directed exactly when it is a product of coordinate initial segments: to realize any pair of coordinates occurring separately take an upper bound of their witnesses. The second coordinate segment is finite. Thus a bounded first coordinate gives a principal ideal; the nonprincipal proper ideals are exactly
\[
 I_{i,k}=\downarrow a_{i-1}\ \cup\
             \{(i,n,\ell):n\in\mathbb N,\ 0\le\ell\le k\},
 \qquad 0\le k<i.
\]
Distinct rows give incomparable such ideals. Indeed an ideal in another row contains only finitely many elements of \(R_i\), whereas \(I_{i,k}\) contains infinitely many. Within row \(i\), the \(I_{i,k}\) form a chain in \(k\).

The explicit classification makes \(J(P)\) well-founded: after leaving the top, any descending chain of nonprincipal ideals stays in one finite row stack, and a principal ideal has only finitely many lower ideals. Every principal rank is finite. Principal ideals below \(I_{i,k}\) have unbounded finite ranks by taking the strictly increasing chain of \((i,n,0)\)'s. The only other proper predecessors of \(I_{i,k}\) are the earlier members of its own stack. Hence \(\rho(I_{i,k})=\omega+k\) by finite induction, and \(\rho(P)=\sup_{i\ge1,k<i}(\omega+k+1)=\omega\cdot2\).

In a chain the principal ideals occur first and have order type at most \(\omega\), since each has only finitely many lower ideals. The nonprincipal proper ideals occur within one finite stack, followed possibly by \(P\). Thus no chain has order type \(\omega\cdot2\). Conversely, the row \(i\) principal chain, followed by its \(i\) nonprincipal ideals and \(P\), gives order type \(\omega+i+1\).

## 3. Sharpness of the first failure height

In any wqo join-semilattice, the ranks in \(J(P)\) are defined, as noted in the source (also \(J(P)\) is a subposet of the well-founded down-set lattice of the wqo \(P\)). Finite ranks are attained by finite chains ending at the chosen ideal, by induction. An ideal \(I\) of rank \(\omega\) is infinite, since a finite ideal has only finitely many subideals. Every infinite subset of a wqo poset has an infinite increasing chain: apply the infinite Ramsey theorem to countably many distinct elements and exclude an antichain and a descending chain. Its principal ideals give a chain of type \(\omega\) strictly below \(I\); append \(I\). Finally a successor rank \(\alpha+1\) has a proper predecessor of rank \(\alpha\), directly from the definition of the rank as a supremum. This inductively attains all ranks \(\omega+n\) by chains of order type \(\omega+n+1\) ending at their ideal. Therefore \(h(J(P))=\omega\cdot2+1\) is the smallest failure height.
