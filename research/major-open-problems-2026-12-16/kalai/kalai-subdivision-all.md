# Kalai for every once-subdivision, with equality for simple roots

Let \(H\) be a finite connected graph. Replace each edge by a path of length two, with distinct internal vertices, obtaining \(J\). Then
\[
                        s(L_J)\ \ge\ 3^{|V(J)|-1},
\]
where \(L_J\) is the potential polytope defined by \(|p_i-p_j|\le1\) on edges modulo constants, and \(s\) counts all nonempty faces including the polytope. Equivalently this holds for the symmetric edge polytope by polarity. We allow parallel edges of \(H\) in the inequality. For **simple** \(H\), equality holds exactly when \(H\) is a tree.

In particular the bound holds whenever an arbitrary connected simple graph has each edge replaced by an internally disjoint path of any even positive length, not necessarily common. This does not treat arbitrary bipartite graphs or assert that subdivision preserves a lower bound in either direction.

This proof uses the companion minimum-three theorem and its particular code construction. First we verify that the construction extends to arbitrary even lengths on a simple 2-connected core. Then we give an induction dealing with parallel threads and arbitrary small degrees.

## 1. Path codes

For potentials on a path of even length \(n=2m\), mark each edge increment fixed positive one, fixed negative one, or free in \((-1,1)\). A path face with counts \(p,q,n-p-q\) of these types has end-difference set on its relative interior
\[
 (2p-n,n-2q)\quad\text{if }p+q<n,
 \qquad \{2p-n\}\quad\text{otherwise}.
\]
It occurs \(\binom np\binom{n-p}q\) times. All path words work at **every** difference in their indicated set, by filling free increments. More generally, a relative-interior face of a graph's potential polytope is identified by its signed tight set. Codes on internally disjoint networks therefore combine exactly when their prescriptions can be realized simultaneously at shared vertices.

For this section divide each path count by \(3^{n-2}\), so length two has the companion's original weights. With both ends in \((0,1)\), retain intervals containing zero as free, intervals beginning or ending at zero as the two strict letters, and singleton zeros as ties. Denote the resulting multiplicities by
\[
 (f_n,s_n,s_n,t_n),\qquad (f_2,s_2,s_2,t_2)=(1,2,2,2).
\]
In each strict direction the retained intervals work for any difference of the corresponding sign and absolute value in \((0,2)\). The three conditional counts, for an exterior preorder leaving the ends incomparable, strictly comparable, or tied, are
\[
               G_n=f_n+2s_n+t_n,\quad
               Y_n=f_n+s_n,\quad X_n=f_n+t_n.
\]
Each is nondecreasing in even \(n\). Indeed, set \(B_n(j)=\Pr\{\operatorname{Bin}(n,1/3)\ge j\}\) and \(b_m=\binom{2m}{m}/3^{2m}\). Using the three equally likely increment labels,
\[
 G_n/9=1-2B_n(m+1),\qquad
 Y_n/9=1-B_n(m)-B_n(m+1),\qquad
 X_n/9=1-2B_n(m)+2b_m .
\]
For \(G_n\) the test is \(p,q\le m\); for \(Y_n\) it is \(p\le m,\ q<m\); for \(X_n\) either both counts are below \(m\) or both equal \(m\). On increasing \(n\) by two and \(j\) by one the tail decrease is
\[
 [4-2j/(n-j+1)]\Pr\{\operatorname{Bin}(n,1/3)=j\}/9
\]
by conditioning on the two new trials. This proves monotonicity of \(G_n,Y_n\). For \(X_n\), use \(\Pr\{\operatorname{Bin}(2m,1/3)=m\}=2^m b_m\) and \(b_{m+1}/b_m=2(2m+1)/(9(m+1))\); the decrease of \(B_n(m)\) is at least \(b_m-b_{m+1}\) since
\[
             (2m+4)2^m\ge5m+7 \quad(m\ge1)
\]
with equality only at \(m=1\). In particular \(X_n>3\) for \(n\ge6\).

A single ordinary comparator may consequently be lengthened without decreasing the normalized total, **after summing over its possible letters**, by conditioning on each feasible exterior code. We do not claim that its individual letter counts are nondecreasing. All the exterior constraints used below are strict comparisons or ties among anchors kept in \((0,1)\), with possibly other auxiliary anchors there. Their only effect on the vertices being tested is the induced reachability preorder. Indeed feasible total-order extensions of the port preorder can always be completed to the remaining anchors: a forbidden strict cycle would already be detected by compressing the exterior paths. This permits successive local replacements.

## 2. Transfer of a saturated star

Recall the companion's selected independent stars: at a center with \(q=2\) or \(3\) neighbors, its ordinary codes are supplemented by the option of one saturated arm to a unique minimum or maximum neighbor at gap exactly two. This latter word prescribes strict inequalities between that neighbor and the others and three free choices of mode on every other arm. No other comparator or auxiliary condition sees the center. For an exterior preorder on the neighbors, let \(h\) denote the ordinary comparator count on the star. Let \(e_i\in\{0,1,2\}\) count in how many directions neighbor \(i\) can be the unique extreme: no other predecessor, respectively no other successor. Thus the original count at this star is
\[
                         h+\sum_i e_i 3^{q-1}.                   \tag{1}
\]

Now let the arm lengths be arbitrary even \(n_i\). Use ordinary comparator words as in §1. To supplement them, when \(i\) is the unique minimum, put the center two above it, or two plus a sufficiently small positive amount above it. More precisely, use as distinguished word on that arm any singleton \(2\) or open interval starting at \(2\). Denote this total weight by \(a_{n_i}\), normalized as in §1. For an interval the small positive amount is chosen below all other neighbor gaps above the minimum, so differences on other arms have absolute value strictly between zero and two. The symmetric rule applies to a unique maximum. The resulting normalized total is at least
\[
        h(n_1,\ldots,n_q)+\sum_i e_i a_{n_i}\prod_{j\ne i}Y_{n_j}, \tag{2}
\]
where \(h(n_1,\ldots,n_q)\) counts the feasible ordinary star words with their new multiplicities. The extra words are disjoint from ordinary words and from one another: only the distinguished arm has its interval beginning at \(2\) or ending at \(-2\), or the corresponding endpoint singleton. The center may be placed after all the other anchor heights have been chosen. Each such code again imposes only strict comparisons or ties among the ordinary anchors.

The bound (2) dominates (1) with a single exceptional row described just below. For an arm of length at least 14 one may use the ordinary comparator of length 14 for the lower bound on \(h\) by §1, and use \(Y_{14}\) and zero as lower bounds for \(Y_{n_i}\) and \(a_{n_i}\) in the other terms. This leaves seven representative lengths; the verification in §4 examines all preorders on the two or three neighbors. The sole exceptional row, up to labeling, has lengths \((2,2,4)\), the two short neighbors tied to each other, and the long one incomparable with them. The value 191 in (2) is smaller than the original 193. In this row allow also both short arms to saturate simultaneously on the same side, the two tied neighbors being placed below the long neighbor or above it. These distinct words add \(2Y_4=26/3\), more than the missing two. The new words require just a tie and a strict comparison, and are recognized by the two endpoint singletons. One may always make such words available when the short neighbors can be tied, irrespective of how the exterior order was obtained. Thus the **same local codebook**, not one chosen by the exterior, suffices.

## 3. Transfer of a diamond

Recall the companion's five-edge gadget with centers \(p,q\) and poles \(x,y\), on edges \(pq,px,py,qx,qy\). Any edge \(xy\) stays exterior. In the original codebook, when all five lengths are two the retained gadget gives the counts
\[
                          (9675,5535,2895)                        \tag{3}
\]
for the poles incomparable, strictly comparable, or tied. We may keep that gadget unchanged in this case.

If some **outer** arm has length at least four, choose names so it is \(qx\). First put length four there and length two elsewhere. Use ordinary comparators on \(qx,qy\); at \(p\) allow the original saturated star with neighbors \(x,y,q\). The three conditional totals are
\[
                          (9805,6159,3537),
\]
dominating (3). These values follow also from the verification below. Thus we can start with this code instead, then lengthen \(qx,qy\) as required by §1 and finally the star at \(p\) by §2.

If only the central path \(pq\) has length greater than two and this length is four, the same choices with the star at \(p\), using (2) on lengths \(2,2,4\), give
\[
                          (10491,6105,3239)
\]
even without the exceptional supplement. If the central length is at least six, just the ordinary comparators, with central length six, already suffice by §4; then lengthen by §1.

These replacements act on disjoint internal variables. A comparison involving auxiliary ordinary anchors still has the same consistency test as in §1, including when some of the constraints share external poles. In the companion construction, none of the selected independent stars meets a marked diamond. Every comparison outside the selected stars and marked diamonds is ordinary. In particular comparing the **totals** in (1)–(3) after fixing the exterior is legitimate at every stage: the unrestricted ordinary anchors outside the network being replaced are always governed by a comparison preorder. Different complete codes give different signed tight sets, since path words are distinguished by edge signs and each local gadget's bookkeeping is disjoint; we replace old families, not add their possibly overlapping new realizations.

Consequently, on a simple 2-connected core of minimum degree at least three, the specific witness family proved in the companion (including its \(K_4\) case) transfers unchanged in normalized size to **all even lengths**. Each path of length \(n\) raises the dimension over its length-two version by \(n-2\), justifying the normalization in §1. Thus the inequality remains strict.

## 4. Small rational verification

This uses the comparison routines `c, kind, orders, extensions` in §2 of the companion. In the final three checks the exterior poles are \(0,1\), the ordinary center \(q\) is 2, the star center \(p\) is new, \(m\) is the central length and \(n\) the length on \(qx\). The three preorders represent all possibilities by global reversal.

```python
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import comb, prod

# Use c, kind, orders and extensions from the companion §2.
def path(n): # n even, 2 through 14
    w=[0,0,0,0]; sat=0
    for p in range(n+1):
        for q in range(n+1-p):
            a,b=2*p-n,n-2*q
            z=comb(n,p)*comb(n-p,q)
            if a<0<b: w[0]+=z
            if a==0<b: w[1]+=z
            if a<0==b: w[2]+=z
            if a==0==b: w[3]+=z
            if a==2<=b: sat+=z
    M=3**(n-2)
    return tuple(Q(t,M) for t in w),Q(sat,M) if n<14 else Q(0)
P={n:path(n) for n in range(2,15,2)}
assert P[2]==(c,1)
def star(R,M,bonus=True):
    q=len(M)
    C=[P[n][0] for n in M]
    E=[(q,i,W) for i,W in enumerate(C)]
    h=sum(z for T,z in extensions(R,1,E))
    if not bonus: return h
    for i,n in enumerate(M):
        n_ext=int(R[i]==1<<i)+int(not any(R[j]>>i & 1 for j in range(q) if j!=i))
        h+=n_ext*P[n][1]*prod(C[j][0]+C[j][1] for j in range(q) if j!=i)
    return h
for q in (2,3):
    for R0 in orders(q):
        base=star(R0,(2,)*q)
        for M in combinations_with_replacement(P,q):
            a=star(R0,M)
            if a<base:
                assert M==(2,2,4) and R0==[3,3,4] and (a,base)==(191,193)
                a+=2*(P[4][0][0]+P[4][0][1])
            assert a>=base
for R0 in ([1,2],[1,3],[3,3]):
    old=(9675,5535,2895)[kind(R0,0,1)]
    for m,n in ((2,4),(4,2),(6,2)):
        a=0
        for T,z in extensions(R0,1,[(2,0,P[n][0]),(2,1,c)]):
            a+=z*star(T,(2,2,m),m!=6)
        assert a>=old
```

## 5. Parallel threads and the reduction to a simple core

We now induct on the number of root edges, allowing parallel edges. A loop if produced by contraction below is interpreted after subdivision as a pendant edge (the repeated inequality has no effect), hence can be removed with its factor three accounted for. A one-vertex edgeless root is trivial. The potential polytope at a vertex gluing is a product because translation is free on each factor before gluing. A root bridge contributes two interval factors after subdivision. Hence we may handle cut vertices and bridges separately and suppose the root has neither. If it is a cycle, possibly a parallel pair, its once-subdivision is an even cycle. Its normalized count is \(X_n/3\) for the corresponding length \(n\), by identifying the ends of the path or imposing difference zero using the path face test. This is at least one, strictly so when \(n\ge6\).

Otherwise suppress paths of root degree-two vertices between branching vertices. No resulting thread has coincident terminals, for that would give a cut vertex or the whole cycle case. More explicitly the two ends of each thread are distinct, though different threads may share their pair of ends. If there are no parallel threads, the suppressed core is simple and 2-connected: a cut vertex would disconnect the original graph as well. It has minimum degree at least three, and each edge corresponds in \(J\) to a path of even length at least two. This is precisely the strict case just proved.

Suppose two threads are parallel, giving paths \(P_a,P_b\) in \(J\) from \(u\) to \(v\), with \(2\le a\le b\) even. The rest \(D\), retaining both terminals, is connected. Otherwise deleting the two threads separates their ends, and each terminal still has at least one other incident edge, since they are branching vertices. This would give a cut vertex at a terminal. The exterior \(D\) is itself a once-subdivision; in particular \(u,v\) are in the same part of a bipartite graph.

For a connected two-terminal network \(K\) of this kind let \(F_K(t)\) count its faces with terminal difference \(t\) attained in the relative interior, divided by \(3^{|V(K)|-2}\), and \(I_K(t)\) the corresponding count restricted to faces with nonconstant terminal difference. These normalizations multiply on parallel joining: face labels glue at a given \(t\) exactly by compatibility there, and the intersection of terminal sets containing \(t\) is nonsingleton precisely if all are open intervals. The terminal sets are singletons or open intervals with even endpoints. Indeed a vertex has a spanning tight tree, and parity gives even differences at same-part terminals; projection of a relative interior gives the relative interior of the projection. Faces at level \(t\) correspond to the nonempty faces of the slice by the signed tight sets.

Write
\[
 X=F_D(0),\qquad Y=F_D(1),\qquad Z=I_D(0),\qquad T=F_D(2).
\]
We have \(Y\ge X\ge Z\) and \(X\ge1\). The latter follows by induction after identifying the terminals, since the slice at 0 is the potential polytope of that graph, a once-subdivision with possible parallel edges or root loops as above. For \(Y\ge X\), each open terminal set containing zero already contains one. For each singleton-zero face choose a coface one dimension higher whose projection rises above zero. Such a coface exists: the tangent cone at a relative-interior point modulo the span of the face is generated by its rays, the directions toward those cofaces, and some direction raises the terminal difference (a small positive value is feasible). The chosen coface has minimum difference zero exactly on the given facet, hence it has open terminal set with left endpoint zero, containing one; distinct singleton faces yield distinct cofaces. This proves the inequality.

For a path of length \(n\) the present normalizations are \(x_n=X_n/3,\ y_n=Y_n/3,\ z_n=f_n/3\). Recall \(x_n\ge1\), \(y_n\) nondecreasing. Count the union of the three slices at \(0,\pm1\) in the parallel join. Any overlap with the central slice consists of open terminal sets straddling zero; these also form the overlap of the two outer slices, by parity. Thus in units of \(3^{|V(J)|-2}\) the count is at least
\[
 X x_a x_b+2Y y_a y_b-2Z z_a z_b
 \ \ge\ x_a x_b+2(y_a y_b-z_a z_b).
\]
Here \(Y\ge Z\), \(X,Y\ge1\), and \(y_n\ge z_n\). The target in these units is three.

* If \(a,b\ge6\), the slice at 1 alone gives at least \(y_6^2=(141/81)^2>3\).
* If \(a=2,4\) and \(b\ge6\), use \(y_a-z_a=2/3\) to obtain at least \(1+(4/3)y_6>3\).
* For \((a,b)=(2,4),(4,4)\), substitute \(x_2=x_4=1,\ (y_2,z_2)=(1,1/3),\ (y_4,z_4)=(13/9,7/9)\) to obtain strict inequality.

Only \(a=b=2\) remains, a repeated root edge. For \(D\) with \(k\ge1\) new parallel paths of length two, the exact count in the same units (using the new graph's vertex count) is
\[
                          X+2Y+\frac{2(T-Z)}{3^k}.
\]
Indeed the three-slice union counts all possibilities meeting \((-2,2)\). At each endpoint \(\pm2\) a two-edge path requires its extreme singleton, contributing the remaining \(T/3^k\) on each side. If \(T\ge Z\) the displayed expression is already at least three. Otherwise the value for \(k=2\) exceeds that for \(k=1\), which is at least three by induction after removing one root edge.

This finishes the induction. In a simple root the repeated-root-edge case cannot occur; the other nontrivial cyclic cases are strict, while a tree gives a product of intervals. This proves the stated equality characterization.

## 6. Scope and prior results

[Mori–Mori–Ohsugi](https://arxiv.org/abs/2612.21463) concern extremal **facet** counts, not this total-face bound. Their terminal-profile perspective is relevant to the network calculations. The regular subdivisions in [Chen–Korchevskaia](https://arxiv.org/abs/1912.02841) are subdivisions of the adjacency **polytope**, distinct from replacing every graph edge by a path. A single cycle is already covered by [Wu–Peng's central hyperplane sections of Hanner polytopes](https://hexagonmath.org/2611.01416v1); the usual edge-increment realization of a general graph uses the entire cycle space of equations, of unbounded codimension. Targeted searches on symmetric edge and Lipschitz polytopes, incidence or subdivision graphs, Lawrence constructions, and Kalai's total-face conjecture did not locate the full bound above. This is not a priority certification.

There is an elementary precise separation from the [locally anti-blocking theorem of Sanyal–Winter](https://arxiv.org/abs/2308.02909). For any bipartite graph \(G\) containing a cycle but of girth at least six, neither \(L_G\) nor its polar is linearly equivalent to a locally anti-blocking polytope. Indeed local anti-blocking in a basis implies that the projections deleting single coordinates preserve the body, and this property passes to the polar in the dual basis by transposition. It suffices to rule it out for \(L_G\). Every vertex \(x\) of \(L_G\) attains \(|\ell_e(x)|=1\) for every edge-difference functional \(\ell_e\), by the tight-tree parity argument. In a basis with the projection property, writing \(x=\sum x_i b_i\), the bound \(|\ell_e(x)-x_i\ell_e(b_i)|\le1\) implies that each nonzero summand \(x_i\ell_e(b_i)\) has the sign of \(\ell_e(x)\). Hence arbitrary coordinate sign changes still give norm at most one on every vertex and so preserve the entire polytope. The polar is therefore unconditional in the dual basis.

But its vertices are exactly the signed edge differences. Each is exposed by putting its positive endpoint at \(1/2\), the negative one at \(-1/2\), all others at zero. No four or fewer distinct edge lines are linearly dependent: the corresponding edges form a forest, and one can strip leaves. A dual vertex of coordinate support at least three would yield four distinct dependent lines by sign flips on two of those coordinates (the resulting four vectors form a parallelogram). Every support of size two yields a pair of lines, spanning that coordinate plane. Two different such supports cannot meet, since that gives four lines in dimension three; nor can there be two distinct pairs on the same support or a singleton support meeting a pair. Thus the edge lines are independent, contrary to a cycle. Every once-subdivision of a simple cyclic graph has the stated girth and parity, so this separation holds throughout the non-tree part of the simple-root theorem.
