# Kalai for every once-subdivided graph with minimum root degree three

Let \(H\) be a connected finite simple graph with minimum degree at least three. In fact we permit minimum degree two if there are at most two vertices of degree two. Replace every edge by a path of length two, obtaining \(J=\operatorname{Sub} H\). Then
\[
 s(L_J)>3^{|V(J)|-1},
\]
where \(L_J\) is the potential polytope \(|p_i-p_j|\le1\) for edges \(ij\), modulo constants, and \(s\) counts all nonempty faces including the polytope. Equivalently this holds for the symmetric edge polytope by polarity. There is **no maximum-degree, regularity, or girth assumption**. In particular triangles of the root need not be disjoint.

We prove this using comparison codes with extra local faces at triangles. The full finite checks use only integer/rational arithmetic and are included below. This does not claim that subdivision preserves the bound in either direction.

## 1. Compressed counts and two tie inequalities

Give original vertices (anchors) real heights in \((0,1)\). A subdivision vertex may be free at height \(1/2\), upper at one above the smaller endpoint height, or lower at one below the larger. In the latter two modes its signed tight contacts determine the trichotomy of the endpoints, including equality. Thus each root edge is a comparator with four letters
\[
 (\text{free},<,>,=)\quad\text{of multiplicities}\quad c=(1,2,2,2).
\]
Free imposes no comparison. Direct strict letters from smaller to larger and tie letters both ways. A word is feasible precisely when no directed cycle has a strict step: contract tie classes and order the remaining acyclic constraints in \((0,1)\). Write \(Z(F)\) for the weighted count of feasible words of a graph \(F\), i.e. the ordinary count including the two mode choices for each nonfree letter. Distinct such codes give distinct signed tight sets, hence distinct relative-interior faces. In particular \(s(L_{\operatorname{Sub} F})\ge Z(F)\) for connected \(F\).

A feasible word defines a reachability preorder: one-way reachability means strict comparison, two-way reachability means tie, and no path in either direction means incomparable. In extending a word by fresh vertices or edges, it suffices to keep the induced preorder on the old ports involved. Old paths compress to their comparisons, and conversely every comparison expands to such a path, with strictness preserved.

The next estimates apply also when some additional strict comparisons have been imposed in advance (assuming feasibility). Sample a feasible code uniformly, **including** its multiplicities. Denote the probabilities of tie and incomparability of any two distinct anchors \(x,y\) by \(P_T,P_I\). Then
\[
                  P_T\le2/7,\qquad P_T-P_I\le1/7.                 \tag{1}
\]
To see this, first suppose their distance in the undirected graph of ordinary comparators, excluding any imposed strict comparisons, is \(\ell\). For each tied code use a deterministic spanning tree of the tie class on tied edges. Choose a nonempty subset of the tree path from \(x\) to \(y\) and cut those edges. Order the resulting pieces along the path, in either direction. Orient every previously tied crossing edge strictly in the chosen order, keeping the upper/lower modes, free letters, and all other comparisons. This is feasible: it only removes directed arcs, and a return path across pieces is impossible since the old class was a single strongly connected component and the new crossing edges advance strictly. The closed preorder interval between \(x,y\), read in their resulting strict direction, is exactly the original class: each new piece lies between by the path, and no outside vertex can enter by arc removal. Thus the original code is recovered by retying all nonfree comparisons in this interval. Different cut sets or directions give distinct outputs by their tie classes and order. Each tied input gives at least \(2(2^\ell-1)\) strictly comparable outputs; a tie is impossible at infinite distance. Also any previous incomparability persists.

If there is no direct comparator, \(\ell\ge2\) and hence the number of strict codes is at least six times the tied count. Otherwise delete the unique direct comparator. In the resulting graph let the incomparable, strict and tied counts be \(i,s,t\). We have \(s\ge6t\), and restoring the comparator gives counts \(i,\,4i+3s,\,2i+3t\), respectively. These imply (1).

## 2. Insertion bounds

For a fixed vertex order, consider the ratios of \(Z\) on consecutive induced prefixes. Normalize the step with \(m\) previous neighbors by dividing that ratio by \(3^{1+m}\), accounting for the new anchor and its newly completed subdivision vertices. Three times the final product is \(Z(F)/3^{|V(F)|+|E(F)|-1}\).

Here are lower bounds \(r_m\) for the normalized ratios:
\[
\begin{array}{c|rrrrrrr}
m&0&1&2&3&4&5&6\\ \hline
r_m&1/3&7/9&223/189&97/63&1.81&2.05&2.14\\
m&7&8&9&10&11&12\\ \hline
r_m&2.26&2.30&2.36&2.37&2.42&2.60
\end{array}                                                     \tag{2}
\]
All terminating decimals denote exact rationals. A bound for any \(j\le m\) may be used, since a chosen extension on \(j\) neighbors can always be completed in at least \(3^{m-j}\) ways by fixing compatible heights and choosing the other modes.

To prove (2), given the previous code partition its \(m\) inputs into tie classes of sizes \(s_i\), partially ordered by reachability. Choose independent uniform modes (free, upper, lower) on the \(m\) new edges. Class \(i\) is tested by a nonfree mode with probability \(u_i=1-3^{-s_i}\), independently across classes. If the tested poset has \(a\) members and \(z\) unordered incomparable pairs, there are at least \(1+2a+4z\) possible trichotomy patterns of the new height:

* Strict positions relative to every tested class give one per order ideal, hence at least \(1+a+z\) by counting antichains of sizes zero through two.
* For a tie with exactly one tested class \(p\), place all its predecessors below and successors above. Each ideal among its incomparable classes can be put below too, the rest above. This gives at least \(1+\#\{q:q\parallel p\}\) choices; summing gives \(a+2z\).
* A tie with exactly two incomparable tested classes gives at least one choice per such pair: put their strict predecessors below and the rest above.

These assignments do not require preserving incomparabilities. They are consistent with the tested preorder, hence extend to the old code by the path-compression observation in §1. Taking mode expectations, the normalized extension count for a given old code is at least \(W/3\), where
\[
 W=1+2\sum_i u_i+4\sum_{i<j:\ i\parallel j}u_i u_j .
\]
Let \(N=\sum_i\binom{s_i}{2}\), \(I=\sum_{i<j:\ i\parallel j}s_i s_j\), \(M=\binom m2\). By (1),
\(\mathbb E(N-I)\le M/7,\ \mathbb E N\le 2M/7\).
For each \(m\le12\), the arithmetic certificate in §6 chooses nonnegative \(a_m,b_m\) and checks
\[
 W+a_m(N-I-M/7)+b_m(N-2M/7)\ \ge\ 3 r_m
\]
on every partition, bounding each incomparable term \(4u_i u_j-a_m s_i s_j\) from below by its minimum with zero. This proves (2) after averaging. The cases \(m=0,1\) are immediate.

### A sharper two-input estimate

When \(m=2\), suppose the two previous neighbors \(x,y\) are **nonadjacent**. If one, say \(x\), has degree at most two in the previous prefix, the normalized ratio is strictly greater than \(1/A=9/7\), where \(A:=r_1=7/9\). The other old degree is unrestricted.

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
\end{array}                                                     \tag{3}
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

Write \(N\) for the number of the two ties with \(y\). Our baseline is \(420-816N\). The only possible deficit in (3) is 752 when one is tied and one incomparable. But by §1 each such code supplies at least four distinct outputs in the last row: split the tied pair, whose distance in \(F_0\) is at least two because the direct edges were deleted. The other vertex remains incomparable to both. The outputs are disjoint also between the two choices of tied pair, since the strictly comparable pair identifies which was split. Their surplus of at least \(1012-420=592\) each more than pays the deficit. Now \(\mathbb E N\le2/5\) by §1, so \(\mathbb E D\ge420-816(2/5)>0\), as needed.

## 3. Extra faces at independent stars and diamonds

Write
\[
 R=\frac{243}{223}=\frac{1}{A r_2}>1 .
\]
In this section let \(F\) be a connected graph. We will count additional faces over the ordinary code count \(Z(F)\).

### 3.1 Saturated stars

Given an independent set \(W\) of vertices of degrees two or three, allow **either** the usual code at each \(w\in W\) **or** this extra choice. Pick one neighbor \(x\) strictly below all the other neighbors of \(w\), and set \(p_w=p_x+2\); or pick one strictly above all the others and set \(p_w=p_x-2\). The subdivision vertex on \(wx\) is at the midpoint, so its two tight contacts have opposite signs. On each other incident edge the anchor difference has absolute value strictly between one and two, and there are three choices as before (use the midpoint for free). Keep every nonsaturated anchor in \((0,1)\). The independence of \(W\) ensures no edge joins two saturated anchors. The code at a saturated star determines only strict comparisons among its neighbors and one of three modes per remaining edge. It is disjoint from all ordinary codes: the opposite-sign pair identifies the saturated edge, membership in \(W\) identifies the saturated end, and the signs identify the direction. Conversely each consistent such pattern can be realized by first placing all nonsaturated anchors at compatible heights and then using the prescribed values.

This increases the count by a factor at least \(R^{|W|}\). Enable the choices one vertex at a time. Fix the identities and patterns of any previously saturated stars, **not** the ordinary comparator letters on the remaining graph. This deletes those stars and imposes strict comparisons among their neighbors. The next vertex \(w\) has all its \(q\) neighbors present and is in no imposed comparison by independence. For an old word on this residual graph minus \(w\), let \(h\) count ordinary extensions to \(w\), \(H_*\) the extra extensions. On the input preorder, \(H_*=3^{q-1}\) times the number of possible unique minimum choices plus possible unique maximum choices, i.e. count each individual anchor with no other predecessor, respectively no other successor. Ties count as mutual predecessors. With \(N,I,M\) as in §2 for these \(q\) inputs, the finite check below gives
\[
 223H_*-20h\ \ge\ 160(2M-7N)+50(M-7(N-I)).
\]
By (1) the mean on the right is nonnegative, so enabling this star multiplies the count by at least \(1+20/223=R\) in each conditioned class. This proves the claimed factor.

### 3.2 Diamonds

A marked diamond has adjacent degree-three centers \(p,q\) with the same two other neighbors \(x,y\), called poles. It contains the five edges through the centers; a possible edge joining the poles is **not** part of the gadget. Use a collection of these gadgets with edge-disjoint interiors, centers in no other gadget, meeting only at poles, and with none of their vertices in \(W\). We enable these replacements after all the star choices. At their poles keep ordinary anchor heights in \((0,1)\).

In the once-subdivided diamond replace the ordinary codes on the five edges by a single special comparator of \(x,y\), of multiplicities
\[
 d=(2145,3390,3390,750).
\]
Here is the calculation. Every vertex of the potential polytope of this gadget has connected tight graph: otherwise a small translation of a component in either direction is possible. Conversely connected tight graph gives a vertex. Since the graph is bipartite, a spanning tight tree implies by parity that every edge is tight, and the difference of the two pole potentials is an even integer. Thus a relative-interior face projects under this difference to either a single even integer or an open interval with even endpoints. Retain as free all the intervals containing zero, as tied all singleton zeros, and as strict all intervals starting or ending at zero. Other faces are discarded. Each retained choice works for every corresponding pair of pole heights in \((0,1)\): realize their difference in the projection, then translate. The internal anchor heights need not stay in \((0,1)\). The replaced centers have no other incident edges. As the chosen stars are disjoint from the gadgets and no center can neighbor a chosen star, no extra constraint on a center has to be retained. Distinct comparator labels give disjoint internal signed tight sets; all internal variables of different gadgets are separate.

Given a code on the exterior with the poles incomparable, strictly comparable, or tied, the ordinary five-edge counts are
\[
 (7527,4455,2583),
\]
whereas the replacement gives
\[
 (9675,5535,2895).
\]
Condition on previously saturated stars as above. The exterior can contain already replaced comparators, even parallel to one another or to an ordinary comparator. The probability of a tie at the two poles is still at most \(1/3\), by the first splitting argument of §1 using just one path edge and either direction. On a special comparator turned from tie into strict, map its tie label into a fixed subset of its strict labels; this is injective since \(750\le3390\). No other weight comparison is needed here. Thus the replacement raises total counts by at least \(R^2\): subtract \(R^2\) times the old counts from the new ones; the first difference exceeds the second, the second is positive, and twice the second plus the third is positive. We are replacing the available codes, not adding possibly overlapping codes. Iteration with \(d_*\) diamonds therefore gives
\[
 s(L_{\operatorname{Sub} F})\ge Z(F)\, R^{|W|+2d_*}.              \tag{4}
\]

Here are the small verifications. The first uses the comparison routines of §2. The second uses a spanning tree for vertex enumeration. Each nonempty face is the smallest face containing some nonempty set of vertices; its tight set is the intersection of their signed tight sets. The vertices in that face are exactly those with signed sets containing the intersection, so they give both projection endpoints. The opposite strict count follows by negation.

```python
# Continue with orders, extensions and c from §2.
for q in (2,3):
    E=[(i,q,c) for i in range(q)]
    M=q*(q-1)//2
    for R in orders(q):
        h=sum(n for T,n in extensions(R,1,E))
        pairs=[kind(R,i,j) for i,j in combinations(range(q),2)]
        N=pairs.count(2); I=pairs.count(0)
        # Unique minimum requires no other predecessor, including ties.
        z=sum(not any(i!=j and R[j]>>i & 1 for j in range(q)) for i in range(q))
        z+=sum(R[i]==1<<i for i in range(q))
        H=3**(q-1)*z
        assert 223*H-20*h >= 160*(2*M-7*N)+50*(M-7*(N-I))
E=[(0,2,c),(0,3,c),(1,2,c),(1,3,c),(2,3,c)]
for R in orders(2):
    assert sum(n for T,n in extensions(R,2,E))==(7527,4455,2583)[kind(R,0,1)]
E=[(i,j,c) for i,j in combinations(range(4),2)]
assert sum(n for T,n in extensions([],4,E))==30513
```

```python
from itertools import product
from collections import Counter
H=[(0,1),(0,2),(0,3),(1,2),(1,3)]
E=[(u,4+i) for i,e in enumerate(H) for u in e]
paths=[(0,4),(4,1),(0,5),(5,2),(0,6),(6,3),(1,7),(1,8)]
V=[]
for signs in product([-1,1],repeat=8):
    p=[0]*9
    for (x,y),s in zip(paths,signs): p[y]=p[x]+s
    if all(abs(p[x]-p[y])==1 for x,y in E):
        z=sum(1<<(2*i+int(p[x]<p[y])) for i,(x,y) in enumerate(E))
        V.append((z,p[3]-p[2]))
F=set()
for z,t in V:
    F |= {z & h for h in F}
    F.add(z)
C=Counter()
for h in F:
    A=[t for z,t in V if z & h == h]
    C[min(A),max(A)]+=1
assert sum(q for (i,j),q in C.items() if i<0<j)==2145
assert C[0,0]==750
assert sum(q for (i,j),q in C.items() if i==0<j)==3390
```

## 4. Paying for triangles in a 2-connected block

Let \(F\) be a 2-connected block, \(q\) always denoting degree **inside this block**, and \(b\) the number of degree-two vertices in it. We will prove
\[
 \frac{s(L_{\operatorname{Sub} F})}{3^{|V(F)|+|E(F)|-1}}>
 \begin{cases}
  A^{-1},& b=0,\\
  A^{b-2},& b>0.
 \end{cases}                                                     \tag{5}
\]
If \(F=K_4\), the ordinary count 30513 checked above exceeds \(3^9/A\). Assume otherwise.

Mark every diamond of §3.2. These satisfy the stated disjointness rules. In fact a degree-three center cannot be a center in two different pairs: three degree-three vertices with identical closed neighborhoods would form a \(K_4\) with a fourth vertex, impossible in this block (the fourth vertex would be a cut vertex unless the block was \(K_4\)). A center cannot be a pole in a different pair either. Its three neighbors are its partner and its two poles; if two are centers of another pair not using its partner, those centers share the partner as the other pole, again giving \(K_4\). Thus the diamonds can only meet at poles. If \(d_*\) is their number there are at most \(4d_*\) degree-three vertices in their union.

Call a triangle low if each of its vertices has degree at most three. A low triangle sharing an edge with any other triangle has two degree-three centers on that edge and hence lies in a marked diamond. A low triangle not of this kind cannot even meet a diamond or another triangle: at a common vertex of degree at most three there must be a shared edge. Call these \(t_*\) remaining low triangles isolated. Let \(S\) consist of all degree-three vertices not in the diamonds or the isolated low triangles which lie in a triangle; every triangle containing such a vertex has some vertex of degree at least four.

Take an independent set \(W\) in the induced graph on \(S\) and all vertices of the isolated low triangles, with
\[
                         |W|\ge t_*+|S|/3.
\]
Indeed each component has maximum degree three and, if it has a vertex of induced degree at most two, is greedily 3-colorable by ordering vertices in reverse tree order toward that vertex (every nonroot has a later parent). If there is a cubic component it is the entire connected block and consists only of isolated low triangles, since a member of \(S\) has an outside neighbor. In that case contract the triangles, obtaining a cubic multigraph without loops. Select one outgoing edge at every unit with no mutual selection of the same edge: use an oriented cycle (a parallel pair is allowed), and point the rest toward that cycle. Choosing in each triangle the vertex of its selected edge gives the required independent set.

Compare bounds from two orders of the **original** block. Multiply the normalized insertion estimates over both orders and take the square root at the end, since the final ordinary code count is the same. In this paired calculation, (4) supplies the further factor
\[
                      R^{\,4d_*+2t_*+2|S|/3}.                    \tag{6}
\]
We now explain precisely which losses it pays.

Put an initial set of vertices first, in the same order in both calculations. All vertices of degree at least 13 are initial; further vertices may be included as described below. Write \(k\) for the number of initial neighbors of each other vertex. The noninitial vertices are processed in opposite orders, apart from end conventions in §5 when there is no initial set. At every ordinary (nonexceptional) noninitial vertex both earlier counts \(m,m'\) are positive and \(m+m'=q+k\). Consider first just such vertices with \(q=3,k=0\). One count is one and the other two. Thus the product of their two factors is at least \(A r_2=1/R\). We account as follows.

* In a marked diamond, (6) pays this factor \(R\) for every such degree-three vertex, at most four per diamond.
* Otherwise, if the two inputs in the merge (the two-input insertion) are nonadjacent, no payment is needed when either has prefix degree at most two, by §2. If both have prefix degree at least three, charge a factor \(L:=\sqrt R\) to each of them. In particular both then have block degree at least four, since the merge itself is still to be added.
* For adjacent inputs at an isolated low triangle, the two edges from the vertex to those inputs must lie in that triangle. Only an extreme vertex of the triangle in the first order can have both triangle neighbors on the same side in one of the two orders, so there are at most two such payments per triangle. For the special order of §5 where a degree-two vertex \(w\) remains last both times, if it belongs to such a triangle there are only two other vertices anyway. Hence \(R^{2t_*}\) suffices.
* The remaining adjacent-input cases are vertices in \(S\). Spend \(R^{2/3}\) from (6) at each such vertex. At least one of the adjacent inputs has degree at least four; charge the remaining factor \(R^{1/3}\le L\) to one such input.

Thus charges go only to noninitial earlier vertices of degree at least four, since the charging vertex has \(k=0\). Each edge between two noninitial vertices can be charged at most once in total: the relative order reverses, except for edges at the special last vertex, which has degree two and can neither receive nor make charges.

## 5. Orders and the remaining factors

Put \(B=237/200\). Begin the initial set with all vertices of degree at least 13; repeatedly add any vertex with at least five neighbors already initial until this is impossible. A noninitial vertex then has \(q\le12\), \(k\le4\).

If there are initial vertices, order the others so each has an earlier neighbor both in this order and in its reverse, always keeping the initial vertices first. For ordering only, identify the initial vertices to one old root. In each remaining connected component, if there is just one vertex it is done. Otherwise there are two distinct vertices adjacent to the root (else deleting the sole contact disconnects \(F\)). Start with a simple path between them, thereby making a cycle through the root. While any vertices in the component remain, each remaining piece has two distinct contacts with the ordered set including the root, since deleting a sole nonroot contact would disconnect \(F\), and every such piece has a nonroot contact by connectivity of the original component. Insert an ear between two contacts in the existing order, viewing the root as both beginning and end when necessary. Each inserted vertex then has neighbors on both sides, with the root counting on either side. Concatenate the resulting component orders. Use the same initial order in both calculations, followed by opposite orders of the other vertices.

For any ordinary noninitial vertex with positive earlier counts \(m,m'\) summing to \(q+k\), other than the \(q=3,k=0\) case covered in §4, the numerical test below gives
\[
 r_m r_{m'}\ge
 \begin{cases}
 A^2 B^k,& q=2,\\
 B^k,& q=3,\ k\ge1,\\
 B^k L^{q-k},& 4\le q\le 12 .
 \end{cases}                                                     \tag{7}
\]
The last power pays all possible charges on the \(q-k\) edges to other noninitial vertices. This leaves \(A^{2b}\) times a factor \(B\) for each initial-noninitial incidence, in the paired product including (6).

Choose a uniform random ordering among the initial vertices and average the logarithmic lower bound to find one good order. For an initial vertex of degree \(q\) with \(j\) initial neighbors, its earlier count is uniform on \(0,\ldots,j\). With the \(q-j\) supplied factors \(B\), its contribution to the paired logarithm is at least
\[
 \frac{2}{j+1}\log\left(\prod_{i=0}^j r_{\min(i,5)}\right)+(q-j)\log B>0.
\]
Indeed if \(j<5\), necessarily \(q\ge13\), and otherwise the product through five already exceeds one. Thus when any initial vertices exist the ratio in (5) exceeds \(3A^b\), sufficient because \(3A^2>1\).

### No initial vertices

When \(b=0\), use an order from one vertex to an adjacent one with each interior vertex having an earlier and a later neighbor. Start from a cycle through that edge and insert ears as above; use the full reverse as the second order. The interior vertices have exactly the preceding accounting with \(k=0\). Each end of degree \(q\ge3\) has paired product at least \(r_q/3\), and can be charged at most \(q\) times if \(q\ge4\), never if \(q=3\). After charges it leaves more than \(1/(3A)\) by the numerical test below. Thus the geometric mean times three exceeds \(1/A\).

When \(b>0\), let \(w\) have degree two, with distinct neighbors \(a,c\). Use such an order starting at \(a\) and ending at \(w\); then \(c\) must be penultimate. Reverse just the part before \(w\), leaving it last. Except at \(a,c,w\), the complementary calculation with \(k=0\) applies. In particular no charge goes to \(w\) or comes from it, and every edge between the other vertices is reversed. At \(w\) the factor is at least \(r_2\) in each order. Each of \(a,c\) is first once and penultimate once. If its degree \(q\ge3\), the paired product after at most \(q-1\) charges for \(q\ge4\), or none for \(q=3\), is at least \(r_2/3\). If its degree is two, it contributes \(A/3>A^2 r_2/3\). Multiplying and taking square roots, the resulting ratio is at least
\[
 3r_2\,(r_2/3)\, A^{b-1}>A^{b-2}
\]
since \(A r_2^2>1\). This finishes (5).

## 6. Rational certificate for (2), (7) and the other constants

For each partition the first loop tests even the most adverse choice of the set of incomparable pairs without requiring that a partial order realizes that choice. The \(a_m,b_m\) are the variables `a,b` in the loop. The other tests use \(L^2=R\).

```python
from fractions import Fraction as Q
from itertools import combinations
def parts(n,k=1):
    if n==0: yield ()
    for i in range(k,n+1):
        for p in parts(n-i,i): yield (i,)+p
def u(s): return 1-Q(1,3**s)
r=[Q(1,3),Q(7,9),Q(223,189),Q(97,63)]+[Q(j,100) for j in (181,205,214,226,230,236,237,242,260)]
lambdas=[None,None,Q(8,9),Q(8,9)]+[Q(j,10000) for j in (7901,5706,4121,3170,2439,1967,1587,1326,1560)]
for m in range(2,13):
    a=lambdas[m]
    b=Q(14,100) if m==12 else 0
    for p in parts(m):
        z=1+2*sum(u(s) for s in p)
        z+=b*(sum(s*(s-1)//2 for s in p)-Q(m*(m-1),7))
        z+=a*(sum(s*(s-1)//2 for s in p)-Q(m*(m-1),14))
        z+=sum(min(0,4*u(s)*u(t)-a*s*t) for s,t in combinations(p,2))
        assert z>=3*r[m],(m,p,float(z/3))
A=r[1]; D=Q(243,223); B=Q(237,200)
assert A*r[2]*D==1 and A*r[2]**2>1 and 3*A**2>1
prod=Q(1)
for j in range(6):
    prod*=r[j]
    if j<5: assert prod**2 * B**((13-j)*(j+1))>1
assert prod>1 and r[5]>1
for q in range(2,13):
    if q>=3:
        assert (A*r[q])**2>D**(q if q>=4 else 0)
        assert r[q-1]**2>=r[2]**2*D**(q-1 if q>=4 else 0)
    for k in range(min(q,4)+1):
        if (q,k)==(3,0): continue
        for m in range(max(k,1),q+1):
            t=q+k-m
            if t==0: continue
            e=3*(q-k) if q>=4 else 0
            lhs=r[m]*r[t]/(B**k)
            if q==2: lhs/=A**2
            assert lhs**6>=D**e,(q,k,m,t)
```

## 7. Blocks and bridges

Let \(n\) be the number of 2-connected blocks of \(H\), \(n_0\) the number among them with \(b=0\), and \(e\) the number of bridges. There is at least one 2-connected block by minimum degree two. If there is only one block in all, (5) suffices. Otherwise
\[
  \sum b+n_0\le 2n .
\]
Indeed for a vertex incident with \(k\) 2-connected blocks and \(h\) bridges, when \(k+h\ge2\) count all its block incidences, \(k\le2(k+h-1)-h\). This includes every contribution to \(b\) at such a vertex. It also covers a further one per zero-\(b\) block, since each such block has at least one vertex incident to another block or bridge. At vertices with \(k+h=1\) there is no bridge leaf by minimum degree two, and at most two contributions to \(b\) of this kind in total, from genuine degree-two vertices of \(H\). Sum using the block-cut tree identity \(\sum_v(k_v+h_v-1)=n+e-1\) and \(\sum_v h_v=2e\). This yields the displayed inequality.

Potentials modulo constants glue independently over blocks at a common vertex. Thus \(L_J\) is a Cartesian product of the potentials on the subdivided 2-connected blocks and two intervals per bridge. Face counts and Kalai targets multiply, bridges contributing ratio one. The bound (5) gives a strict ratio exceeding \(A^{\sum b+n_0-2n}\ge1\).
