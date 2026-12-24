# Kalai for once-subdivisions of triangle-free roots of minimum degree three

Let \(H\) be a connected finite simple triangle-free graph with minimum degree at least three. In fact we permit minimum degree two if there are at most two vertices of degree two. Let \(J=\operatorname{Sub} H\) denote the graph obtained by subdividing each edge once. Then
\[
 s(L_J)>3^{|V(J)|-1},
\]
where \(L_J\) is the potential polytope \(|p_i-p_j|\le1\) for edges \(ij\), modulo constants, and \(s\) counts all nonempty faces including the polytope. Equivalently this holds for the symmetric edge polytope by polarity. There is **no maximum-degree, regularity, connectivity beyond connectedness, or 4-cycle exclusion**. In the bridgeless case the conclusion also permits arbitrary additional edges on the original vertices and additional independent vertices with arbitrary nonempty neighborhoods among the original vertices.

## 1. Compressed counts and a tie bound

Give original vertices heights in \((0,1)\). A subdivision vertex may be free at height \(1/2\), upper at one above the smaller endpoint height, or lower at one below the larger. In the latter two modes its signed tight contacts determine the trichotomy of the endpoints, including equality. Thus each root edge is a comparator with four letters
\[
 (\text{free},<,>,=)\quad\text{of multiplicities}\quad (1,2,2,2).
\]
Free imposes no comparison. Direct strict letters from smaller to larger and tie letters both ways. A word is feasible precisely when no directed cycle has a strict step: contract tie classes and order the remaining acyclic constraints in \((0,1)\). Write \(Z(F)\) for the weighted count of feasible words of a graph \(F\), i.e. the ordinary count including the two mode choices for each nonfree letter. Distinct such codes give distinct signed tight sets, hence distinct relative-interior faces. In particular
\[
 s(L_{\operatorname{Sub} F})\ge Z(F)
\]
for connected \(F\). A word defines a reachability preorder: one-way reachability means strict comparison, two-way reachability means tie, and no path in either direction means incomparable. In extending a word by fresh vertices or edges, it suffices to keep the induced preorder on the old ports involved. Old paths compress to their comparisons, and conversely every comparison expands to such a path, with strictness preserved.

Choose an old code uniformly, **including** its multiplicities. For distinct old vertices at old graph distance \(\ell\), the probability they are tied is at most \(1/(2\ell+1)\), interpreted as zero for infinite distance. Indeed, given a tied code, take a fixed spanning tree of the tie class using tied edges. For each tree edge on the path between the two vertices, split the class along that edge. Keep every free letter and every upper/lower mode. Orient all previously tied crossing edges strictly in the same direction, either way. This removes arcs, so it remains feasible: in particular the two new tie classes cannot be rejoined by an old external directed path, since that would have been part of the old class. Each output with the two vertices now strictly comparable recovers the input by uniting their two tie classes and retightening all nonfree comparisons between them. The at least \(2\ell\) outputs from one input are distinct by their two classes and direction. Incomparabilities present before splitting are preserved.

## 2. Insertion bounds

For a fixed vertex order, consider the ratios of \(Z\) on consecutive induced prefixes. Normalize the step with \(m\) previous neighbors by dividing that ratio by \(3^{1+m}\), accounting for the new anchor and its newly completed subdivision vertices. Three times the final product is \(Z(F)/3^{|V(F)|+|E(F)|-1}\).

Assume no two of the \(m\) previous neighbors are adjacent, as is automatic in the triangle-free setting. A lower bound on the normalized ratio is \(r_0=1/3\), and for \(m\ge1\)
\[
 f(s)=\frac{1-3^{-s}}{s},\qquad v_m=1+\frac{m-1}{5},\qquad
 r_m=\frac{1+2m\bar f(v_m)}3 ,
\]
where \(\bar f\) interpolates \(f\) linearly between consecutive positive integers. To see this, given an old word, fix distinct heights in a compatible order on its tie classes. For an incoming edge choose one of the three modes. If the nonfree edges test \(D\) distinct heights, the new height has \(2D+1\) distinguishable choices, the tested heights themselves and the gaps. Thus the normalized number of extensions is at least
\[
 \frac{1+2\sum_i(1-3^{-s_i})}{3},
\]
with \(s_i\) the multiplicities of the previous neighbors among the tie classes: a given group is untested for exactly a fraction \(3^{-s_i}\) of the mode vectors. Rewrite the sum as one term \(f(s)\) for each previous neighbor, using the size of its group. Its expected group size is at most \(v_m\) by §1 since any pair has distance at least two in the old graph. Since \(f(s)=\int_{1/3}^1 t^{s-1}dt\) is decreasing and convex, so is \(\bar f\); Jensen proves the bound. One may use \(r_j\) for any \(1\le j\le m\) by retaining just \(j\) neighbors in this argument. In particular
\[
 A:=r_1=7/9,\qquad r_2=157/135,\qquad r_3=67/45.
\]

### A sharper two-input estimate

When \(m=2\), write \(x,y\) for the two nonadjacent previous neighbors. If **one**, say \(x\), has degree at most two in the previous prefix, the normalized ratio is **strictly greater than** \(1/A=9/7\), irrespective of the degree of \(y\).

Indeed the new vertex gives respectively 49, 33, 25 extensions when \(x,y\) are incomparable, strictly comparable, or tied. For example when both edges are nonfree the respective numbers of trichotomy pairs are \(9,5,3\) and their weight is four, with thirteen further choices when at least one is free. We need the mean of these counts to exceed \(243/7\). If the old degree of \(x\) is zero this is immediate. If one, delete \(x\) and condition on the code on the remaining graph. Its neighbor \(u\ne y\) is incomparable, strictly comparable or tied with \(y\); restoring \(x\), the seven choices give total extension counts \(343,279,231\) respectively. The tie event has probability at most \(1/3\), so the average exceeds the requirement.

For old degree two write the neighbors of \(x\) as \(u,v\). Delete \(x\), and also delete any of the \(k\in\{0,1,2\}\) edges from \(y\) directly to \(u,v\). Call the remainder \(F_0\). For each old code on \(F_0\), let \(a_0,a_1,a_2\) count restorations of the deleted edges and \(x\) by the resulting status of \(x,y\) (incomparable, strict, tied). Put
\[
 D=\frac{7(49a_0+33a_1+25a_2)-243(a_0+a_1+a_2)}{3^k}.
\]
It suffices that the uniform mean of \(D\) **on \(F_0\)** is positive, since summing the numerator restores the correct weights in both prefix counts. Here are lower bounds, valid simultaneously for all \(k\), on the preorders of \(u,v,y\) in \(F_0\):
\[
\begin{array}{l|r}
 \text{status of }y\text{ against }u,v &D\text{ at least}\\ \hline
 \text{both tied}&-636\\
 \text{one tied, one strict}&-396\\
 \text{one tied, one incomparable}&-1148\\
 \text{no tie}&420\\
 \text{one strict, other incomparable to both}&1012
\end{array}                                                     \tag{1}
\]
The last row sharpens a subcase of the preceding one. The short verification below uses \(u,v,y,x=0,1,2,3\), restoring any direct edges at \(u\) first by symmetry; it tests all 29 preorders of the three old labels by transitive closure. The letter indices are free, forward, backward and tie, in that order.

```python
from itertools import product, combinations
from fractions import Fraction as Q
# Relation matrix: 0 incomparable, 1 forward, 2 backward, 3 tie.
def close(T):
    n=len(T)
    for k in range(n):
        for i in range(n):
            if T[i]>>k & 1: T[i] |= T[k]
def orders(n):
    for w in product(range(4), repeat=n*(n-1)//2):
        R=[1<<i for i in range(n)]
        for (i,j),e in zip(combinations(range(n),2),w):
            if e&1: R[i] |= 1<<j
            if e&2: R[j] |= 1<<i
        T=R[:]; close(T)
        if T==R: yield R
c=(1,2,2,2)
def extensions(R,m,E):
    n=len(R)
    strict=[(i,j) for i in range(n) for j in range(n)
             if R[i]>>j & 1 and not R[j]>>i & 1]
    for w in product(range(4),repeat=len(E)):
        T=R+[1<<i for i in range(n,n+m)]
        S=strict[:]; a=1
        for (i,j,W),e in zip(E,w):
            a*=W[e]
            if e&1: T[i] |= 1<<j
            if e&2: T[j] |= 1<<i
            if e==1: S.append((i,j))
            if e==2: S.append((j,i))
        close(T)
        if not any(T[j]>>i & 1 for i,j in S): yield T,a
def kind(T,x,y): return ((T[x]>>y)&1)+((T[y]>>x)&1)
for k in range(3):
    E=[(i,3,c) for i in range(2)]+[(i,2,c) for i in range(k)]
    for R in orders(3):
        H=[0,0,0]
        for T,q in extensions(R,1,E): H[kind(T,2,3)]+=q
        D=sum(u*(7*v-243) for u,v in zip(H,(49,33,25)))
        Y=sorted(kind(R,i,2) for i in (0,1))
        if Y==[2,2]: L=-636
        elif Y==[1,2]: L=-396
        elif Y==[0,2]: L=-1148
        elif Y==[0,1] and kind(R,0,1)==0: L=1012
        else: L=420
        assert D >= L*3**k
```

Write \(N\) for the number of the two ties with \(y\). Our baseline is \(420-816N\). The only possible deficit in (1) is 752 when one is tied and one incomparable. But by §1 each such code supplies at least four distinct outputs in the last row: split the tied pair, whose distance in \(F_0\) is at least two because the direct edges were deleted. The other vertex remains incomparable to both. The outputs are disjoint also between the two choices of tied pair, since the strictly comparable pair identifies which was split. Their surplus of at least \(1012-420=592\) each more than pays the deficit. Now \(\mathbb E N\le2/5\) by §1, so \(\mathbb E D\ge420-816(2/5)>0\), as needed.

## 3. Accounting on a 2-connected block

Let \(F\) be a 2-connected block, \(q\) always denoting degree **inside this block**, and \(b\) the number of vertices of degree two in it. We prove
\[
 \frac{Z(F)}{3^{|V(F)|+|E(F)|-1}}>
 \begin{cases}
 A^{-1},& b=0,\\
 A^{b-2},& b>0.
 \end{cases}                                                     \tag{2}
\]
Use
\[
 B=A r_3=469/405,\qquad L=(A r_2)^{-1/2}>1.
\]
We use products of bounds from **two orders** of a fixed vertex set, taking the square root at the end; both target the identical code count, not disjoint subsets to be added.

Declare all vertices of degree at least 15 large. If any exist, insert all of them first, in the same order in both calculations. A vertex of degree \(q\le14\) is small; let \(k\) count its large neighbors. Order the small vertices so that each small vertex has an earlier neighbor both in this order and in its reverse, always keeping the large vertices processed first. Such an order exists: identify the large vertices to one old root for ordering only. Each remaining connected component has a neighbor of that root. If it has just one vertex it is done. Otherwise there are two distinct vertices adjacent to the root (else deleting the sole contact disconnects \(F\)). Start with a simple path between them, thereby making a cycle through the root. While any vertices in the component remain, each remaining piece has two distinct contacts with the ordered set including the root, since deleting a sole nonroot contact would disconnect \(F\), and every such piece has a nonroot contact by connectivity of the original component. Insert an ear between two contacts in the existing order, viewing the root as both beginning and end when necessary. Each inserted vertex then has neighbors on both sides, with the root counting on either side. Concatenate the resulting component orders. In the two orders a small vertex has positive earlier counts \(m,t\) with \(m+t=q+k\).

If there are no large vertices, we will instead use the end conventions given below. For now consider all nonexceptional small vertices with these complementary earlier counts (then \(k=0\) in the no-large case).

* For \(q=2\) the product of normalized factors is at least \(A^2B^k\). Indeed for \(k=0,1,2\) the possible pairs up to reversal are \((1,1),(1,2),(2,2)\).
* For \(q=3,k=0\), the counts are one and two. The product is at least one by the sharper estimate unless **both** inputs of the two-input insertion already have prefix degree at least three. In that case the product is at least \(Ar_2=L^{-2}\); charge a factor \(L\) to each of those two inputs.
* For every other small vertex with \(q\ge3\), the product is at least
\[
 r_m r_t\ \ge\ B^k L^{\min(q-k,\,2(q-3))}.                        \tag{3}
\]
The elementary numerical inequalities here and below are verified with rational arithmetic at the end.

For the last bullet the power of \(L\) covers all charges to that vertex. Only a later small neighbor can charge, and each incident small edge is used in at most one order since their relative order reverses. Also in either order at most \(q-3\) incident edges can charge, since at a charged edge at least three neighbors have already been processed. No large vertex can be charged: the charging vertex has \(k=0\). No vertex of degree at most three can be charged either. This pays every charge, leaving at least \(A^{2b}\) times one factor \(B\) for each large-small incidence, in the product over the two orders.

For the large vertices use a uniform random ordering among themselves, taking the mean of the logarithmic lower bound to find one good order. For a large vertex of degree \(q\) with \(d\) large neighbors, its earlier count is uniform on \(0,\ldots,d\). With the \(q-d\) supplied factors \(B\), its contribution to the paired logarithm is at least
\[
 \frac{2}{d+1}\log\left(\prod_{j=0}^d r_{\min(j,6)}\right)+(q-d)\log B>0.
\]
Indeed \(B^{15}>9\) already covers the isolated large vertex; the other cases are checked below. Thus when any large vertices exist, the ratio in (2) exceeds \(3 A^b\), sufficient because \(3A^2>1\).

### No large vertices

When \(b=0\), use an order from one vertex to an adjacent one with each interior vertex having an earlier and a later neighbor. Start from a cycle through that edge and insert ears as above; use the full reverse as the second order. The interior vertices have exactly the preceding accounting with \(k=0\). Each end of degree \(q\ge3\) has paired product at least \(r_q/3\), and can be charged only in the order where it comes first, at most \(q-3\) times. After charges it leaves at least \(r_2/3\), and in fact exceeds \(1/(3A)\) by the numerical test below. Thus the geometric mean times three exceeds \(1/A\).

When \(b>0\), let \(w\) have degree two, with distinct neighbors \(a,c\). Use such an order starting at \(a\) and ending at \(w\); then \(c\) must be penultimate. Reverse just the part before \(w\), leaving it last. Except at \(a,c,w\), the same complementary calculation with \(k=0\) applies. In particular no charge goes to \(w\) or comes from it, and every edge between the other vertices is reversed. At \(w\) the factor is at least \(r_2\) in each order. Each of \(a,c\) is first once and penultimate once. If its degree \(q\ge3\), the paired product after at most \(q-3\) charges is at least \(r_{q-1}/(3L^{q-3})\ge r_2/3\). If its degree is two, it contributes \(A/3>A^2 r_2/3\). Multiplying and taking square roots, the resulting ratio is at least
\[
 3r_2\,(r_2/3)\, A^{b-1}>A^{b-2}
\]
since \(A r_2^2>1\). This finishes (2).

The finite numerical checks use \(L^2\) to avoid any rounding.

```python
from fractions import Fraction as Q
def f(s): return Q(3**s-1,s*3**s)
def r(m):
    if not m: return Q(1,3)
    v=1+Q(m-1,5); j=int(v)
    return (1+2*m*((j+1-v)*f(j)+(v-j)*f(j+1)))/3
A=r(1)
B=A*r(3)
L2=1/(A*r(2))
assert A==Q(7,9) and B==Q(469,405) and B**15>9 and L2>1
prod=Q(1)
for d in range(7):
    prod*=r(d)
    if d<6: assert prod**2 * B**((15-d)*(d+1)) > 1
assert prod>1 and r(6)>1
for q in range(3,15):
    assert (A*r(q))**2 > L2**(q-3)
    assert r(q-1)**2 >= r(2)**2 * L2**(q-3)
    for k in range(q+1):
        if (q,k)==(3,0): continue
        z=min(q-k,2*(q-3))
        for m in range(max(k,1),q+1):
            t=q+k-m
            if t>0:
                assert (r(m)*r(t))**2 >= B**(2*k)*L2**z
assert r(2)>A*B and r(2)**2*A>1 and r(2)*A<1 and 3*A**2>1
```

## 4. Blocks and bridges

Let \(n\) be the number of 2-connected blocks of \(H\), \(n_0\) the number among them with \(b=0\), and \(e\) the number of bridges. There is at least one 2-connected block by minimum degree two. If there is only one block in all, (2) suffices. Otherwise
\[
  \sum b+n_0\le 2n .
\]
Indeed for a vertex incident with \(k\) 2-connected blocks and \(h\) bridges, when \(k+h\ge2\) count all its block incidences, \(k\le2(k+h-1)-h\). This includes every contribution to \(b\) at such a vertex. It also covers a further one per zero-\(b\) block, since each such block has at least one vertex incident to another block or bridge. At vertices with \(k+h=1\) there is no bridge leaf by minimum degree two, and at most two contributions to \(b\) of this kind in total, from genuine degree-two vertices of \(H\). Sum using the block-cut tree identity \(\sum_v(k_v+h_v-1)=n+e-1\) and \(\sum_v h_v=2e\). This yields the displayed inequality.

Potentials modulo constants glue independently over blocks at a common vertex. Thus \(L_J\) is a Cartesian product of the potentials on the subdivided 2-connected blocks and two intervals per bridge. Face counts and Kalai targets multiply, bridges contributing ratio one. The bound (2) gives a strict ratio exceeding \(A^{\sum b+n_0-2n}\ge1\).

When \(H\) is bridgeless, the same product bound holds on the compressed counts themselves: a strict directed cycle would be contained in a block, so the comparator codes on distinct blocks combine without further constraints. Hence all anchor heights can be put in \((0,1)\). Additional original-original edges are slack, and each additional independent vertex can be given any one of the three distinguishable modes relative to its neighbors, using their minimum and maximum. This gives another factor three per additional vertex, as asserted.
