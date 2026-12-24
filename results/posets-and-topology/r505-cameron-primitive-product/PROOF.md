# Primitive injective-tuple sequences are not closed under pointwise multiplication

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r505.md). This is not peer review or formal verification.

Proposed proof, not externally verified. The finite exclusion in §4 is computer-assisted; [verifier](verify-primitive-product.py) and [exact expected output](primitive-product-output.txt) are part of the proof.

## 1. Problem and counterexample

For a permutation group $G$ on an infinite set define $F_n(G)$ as its number of orbits on ordered $n$-tuples of **pairwise distinct** elements. Write $\mathcal F_{\rm pr}$ for sequences $(F_n(G))_{n\ge 1}$ of primitive oligomorphic groups. Primitive means transitive with no nontrivial invariant equivalence, and oligomorphic means all these counts are finite.

**Theorem.** $\mathcal F_{\rm pr}$ is not closed under pointwise multiplication. Specifically the sequences for the increasing automorphisms of the rationals and the full affine group of a countably infinite-dimensional vector space over $\mathbb F_2$ have a product which cannot be the sequence of any primitive action. Indeed for every infinite primitive action we have
$$
 F_2=2,\quad F_3=6,\quad F_4=48
 \quad\Longrightarrow\quad F_5\ge840 .
 \tag{1}
$$
The product has prefix $1,2,6,48,720$.

This gives the primitive nonclosure sought in [Peter Cameron, *Counting orbits on subsets and tuples*, Oberwolfach Report 37/2007, pp. 2230–2231, Products](https://publications.mfo.de/bitstream/handle/mfo/3023/OWR_2007_37.pdf?isAllowed=y&sequence=1#page=59); see also the further remark to [Cameron, *Permutation Group Problems*, Problem 25](https://webspace.maths.qmul.ac.uk/p.j.cameron/pgprob.html). The theorem concerns multiplication of the two **sequences**, not an assertion that a Cartesian product action counts injective tuples by multiplying counts. Nor do we claim that this product has no imprimitive realization. The involution-square question in Problem 25 concerns different factors. Cameron's closure observation for groups without algebraicity outside finite parameter sets does not apply: three distinct affine points in our example determine a fourth.

For the increasing group the sequence is $n!$, by homogeneity of the order; it is primitive by transitivity on unordered pairs. In the affine action orbits on tuples $(x_1,\ldots,x_n)$ correspond to the subspaces of affine dependencies which occur,
$$
 \left\{(c_i)\in\mathbb F_2^n:\ \sum c_i=0,\quad \sum c_i x_i=0\right\}.
$$
Indeed after translating $x_1$ to zero the remaining linear dependencies determine the linear map between spans, which extends by bases. Thus the action is oligomorphic. On distinct points every nonzero dependency has even weight at least four. In particular the action is 3-transitive, hence primitive. Up to length five there is at most one nonzero dependency, since two different four-subsets of a five-set have symmetric difference of size two. Each specified four-subset can carry the sole relation: use $0,e_1,e_2,e_1+e_2$ and, if needed, $e_3$ with the $e_i$ independent. Affinely independent tuples always exist. The prefix is therefore $1,1,1,2,6$ as required.

## 2. The order forced by small arities

Assume the hypotheses on the left in (1). If both pair orbits are symmetric they define the edges and nonedges of a nonconstant graph. The graph and its complement are both connected by primitivity. A shortest path between nonadjacent vertices gives an induced path on three vertices; the complement gives a triple with just one edge. These two types supply six distinct labelled graphs, and Ramsey supplies a triangle or independent triple, contradicting $F_3=6$.

Thus reversal interchanges the two pair orbits and either one defines an invariant tournament. There is a transitive triple (take two out-neighbours of a point, for instance on a finite subtournament of size at least four). Its six labellings use all six tuple orbits. Consequently there are no directed triangles and the tournament is a strict linear order preserved by the group.

Let $f_k$ count orbits of increasing $k$-tuples. Then $F_k=k!f_k$, by sorting. A counterexample to (1) would satisfy
$$
 f_3=1,\qquad f_4=2,\qquad f_5\le6.
 \tag{2}
$$
The rest of the proof rules out (2) for any group preserving a linear order. No assumptions on higher orbit counts, homogeneity of a finite-signature structure, or strong amalgamation are made.

## 3. Deletion rows and requests

All positions are numbered from zero. A *row* for an increasing $k$-tuple records $k$ entries, the data of the $(k-1)$-tuples left on deleting each position. When recording an increasing $(k+1)$-tuple as a list of $k$-rows $r_0,\ldots,r_k$, the necessary compatibility condition is
$$
 r_i[j-1]=r_j[i]\qquad(0\le i<j\le k)
 \tag{3}
$$
because both sides record the same double deletion. This is only a necessary condition.

We also need a forced extension rule. Suppose two realized $k$-rows $a,b$ record **actual orbit labels** in their entries. If $a[j-1]=b[i]$ for $i<j$, then:

* for $j>i+1$ some realized list has rows $a,b$ at $i,j$, respectively;
* for $j=i+1$ and $a\ne b$ some realized list has these two rows at $i,j$ in either order.

Indeed take tuples realizing $a,b$. Match their deletions at $j-1,i$ by a group element. On the common increasing $(k-1)$-tuple the extra points lie in gaps $j-1$ and $i$ respectively, where a gap number is the number of common points preceding the new point. In the first case these gaps differ, so sorting forces the indicated placement: deleting the earlier extra point leaves $a$. In the second case the extra points cannot coincide, since the rows differ, but either order is possible for this necessary test. For adjacent positions with identical rows there is no requirement; one cannot assume distinct copies over the base. Call each requirement a *request*.

Colour increasing quadruples by their two actual orbits, $0,1$. The deletion profile of a quintuple is now a binary word of length five. Let $P$ be the set of all profiles realized. Its size is at most six; it contains the all-zero word after a possible colour swap, by Ramsey. Because $f_3=1$, both quadruple orbits can be used over any triple in any gap. Accordingly the projections of $P$ to nonadjacent pairs of positions contain all four pairs of bits. Each adjacent pair admits at least one of the two mixed outcomes. This is the request argument over triples, using distinct quadruple orbits for the adjacent mixed outcome.

For $a,b\in P$ the requests over quadruples apply, since bits are actual quadruple orbits. They apply even if the quintuple profiles are coarser than the quintuple orbits. Let $M$ be the set of **all** lists of six members of $P$ satisfying (3). If a request has no witness in $M$ we reject $P$. A unique witness in $M$ is necessarily realized. In particular it is not necessary to assume all compatible lists are realized.

## 4. Exhaustion through seven points

The [verifier](verify-primitive-product.py) uses Python 3 with only the standard library. Run `python3 verify-primitive-product.py` in this directory. The full output is [here](primitive-product-output.txt). We describe its completeness and checkpoints.

Use the bit-mask value $\sum_{i=0}^4 2^i r[i]$ for a five-row. For each size $s=1,\ldots,6$ the initial $\binom{31}{s-1}$ choices in the code are exactly all possible $P$ of that size containing zero. The function `covers` tests the two-position conditions from triples. The function `amalgams` constructs all lists satisfying (3) by appending row $i$ exactly when its first $i$ entries are the entries at $i-1$ of the preceding rows. At $i=0$ this is the empty prefix. This exhausts compatible lists by induction without any other pruning. Rows are stored by their indices in the supplied list. The functions `requests` and `witnesses` implement §3, allowing either order only in the adjacent case. The counts are:

| $s$ | Initial choices | Pass constraints over triples | Pass all requests over quadruples |
|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 31 | 0 | 0 |
| 3 | 465 | 0 | 0 |
| 4 | 4495 | 0 | 0 |
| 5 | 31465 | 60 | 0 |
| 6 | 169911 | 3591 | 3 |

In particular every survivor has **six** distinct quintuple profiles. Only at this point do we use $f_5\le6$ to infer that the profiles are exact quintuple orbits. We can therefore apply requests over quintuples between forced six-rows, whose entries now record exact quintuple orbits. Any witness would be among the lists of seven elements of $M$ satisfying (3), including lists even with unrealized six-rows. This deliberate overestimate is sufficient.

Here is the last obstruction in detail. Each $P$ is listed by increasing mask value. The entries of $u,v$ below index into this list starting at zero. There are $|M|$ compatible six-rows and $N$ compatible seven-lists. In each case the two six-rows $u,v$ are forced, but no compatible seven-list has $u,v$ at the indicated positions.

| $P$ | size of $M$ | $N$ | $u$ | $v$ | positions |
|:---|---:|---:|:---|:---|:---|
| $0,1,7,16,28,31$ |25|138| $(0,0,0,0,3,3)$ | $(1,1,0,0,0,0)$ | $(2,4)$ |
| $0,3,15,24,30,31$ |25|138| $(5,5,5,5,2,2)$ | $(4,4,5,5,5,5)$ | $(2,4)$ |
| $0,15,23,27,29,30$ |22|38| $(0,5,5,5,5,5)$ | $(5,5,1,2,2,3)$ | $(0,2)$ |

For the three lines respectively, the requests $(i,j,a,b)$ forcing $u$ and $v$ are
$$
 (0,5,0,3),\ (0,4,1,0);\qquad
 (0,5,5,2),\ (0,4,4,5);\qquad
 (0,2,0,5),\ (0,2,5,1).
$$
Here $a,b$ again index $P$. Each request has just one compatible witness. For the final missing request the positions are nonadjacent and $u[j-1]=v[i]$, so the order and the existence of this extension are compulsory. The code raises an exception if any survivor has fewer than six profiles or if it cannot find the missing extension for any survivor. An independent enumeration that builds the six-point patterns directly as two-colourings of the fifteen double-deletion pairs reproduced all six checkpoint rows, the three survivor sets and their seven-point obstructions. This finishes the finite exhaustion, proving (1) and the theorem. $\square$
