# Kalai's bound for every once-subdivided cubic graph

Let \(H\) be finite, connected, simple and cubic. Replace every edge by a path of length two, obtaining \(J\). Then
\[
 s(L_J)>3^{|V(J)|-1},
\]
where \(L_J\) is the polytope of real potentials modulo constants satisfying \(|x_i-x_j|\le1\) on every edge, and \(s\) counts all nonempty faces including the body itself. Equivalently the result holds for the symmetric edge polytope, by polarity. More generally the same strict inequality holds if \(H\) has all degrees two or three and **at most two vertices of degree two**. Bridges are allowed. No large-degree hypothesis, girth assumption or minor exclusion is imposed on the cubic root.

The key is to restore the *two predecessors* at a merge, after conditioning on the rest of the preceding graph, rather than fixing all the preceding heights. This leads to a finite test on preorders of size at most four. The proof includes self-contained rational/integer code for the two short enumerations.

## 1. Comparators and diamonds

Write \(\operatorname{Sub} B\) for the once-subdivision of \(B\). For now let \(B\) be a 2-connected block of \(H\). Thus every degree in \(B\) is two or three. Call its original vertices anchors. Except for two internal anchors of each diamond treated below, give the anchors arbitrary heights in \((0,1)\). A subdivided edge can be free (middle height \(1/2\)), upper (one above the minimum of the ends), or lower (one below their maximum). In the latter two cases the signed tight set also determines the trichotomy of the two heights. Consequently the four letters
\[
   (\text{free},<,>,=)
\]
have multiplicities \(c=(1,2,2,2)\). Free imposes no relation. These multiplicities count disjoint signed tight sets, and a given such set works for **every** pair of heights of the indicated type. Signed tight sets are precisely the codes of relative-interior faces, with no identification between different feasible sets.

If \(B=K_4\), the ordinary comparator count is 30513 (the three-input triangle below with all inputs tied), exceeding \(3^9\). Otherwise any two triangles that intersect share an edge by the degree bound. Their union is an induced diamond \(K_4-e\); the two degree-three centers are saturated, and each pole has at most one external neighbor. No further triangle can meet the diamond: it cannot use either saturated center with an external vertex, and a pole cannot see two external vertices. Thus the triangles not in diamonds are vertex-disjoint and disjoint from every diamond.

Replace each diamond by a single special comparator between its two poles, allowing the other two anchors and all five subdivision vertices of that diamond as internal variables. Its multiplicities are
\[
 d=(2145,3390,3390,750).
\]
Here is the calculation. Every vertex of the potential polytope of the subdivided diamond has connected tight graph: otherwise a small translation of a component in either direction is possible. Conversely connected tight graph gives a vertex. Since the graph is bipartite, a spanning tight tree implies by parity that **every** edge is tight, and the difference of the two pole potentials is an even integer. Thus a relative-interior face projects under this difference to either a single even integer or an open interval with even endpoints (linear maps preserve relative interiors onto their images). Retain as free all the intervals containing zero, as tied all singleton zeros, and as strict all intervals starting or ending at zero. Other faces are discarded. Each retained choice works for every corresponding pair of pole heights in \((0,1)\): realize their difference in the projection, then translate. This also explains why using the entire internal diamond is helpful.

The following verification uses one spanning tree for vertex enumeration. Each nonempty face is the smallest face containing some nonempty set of vertices; its tight set is the intersection of their signed tight sets. The vertices in that face are exactly those with signed sets containing the intersection, so they give both projection endpoints. The opposite strict count follows by negation.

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

After these replacements a code is a letter and a choice within its multiplicity at each comparator. It is feasible exactly when, orienting strict comparisons from smaller to larger and equality in both directions, no directed cycle contains a strict step. Indeed one can contract ties and order the remaining acyclic constraints in \((0,1)\). Realize each chosen internal face as described above; disjoint internal variables allow simultaneous realization. The number of feasible codes, equivalently the sum of products of multiplicities of consistent letters, is a lower bound for \(s(L_{\operatorname{Sub}B})\).

## 2. Units and their incremental factors

Contract each isolated triangle and each diamond in \(B\) into one unit, keeping all external edges, including any resulting parallel edges. An ordinary vertex is a unit A, a triangle T, a diamond D. The contraction is for ordering only; all comparisons are still made at the individual ports. A unit, if not alone, has external degree two or three: no external edge can be a bridge, by 2-connectivity before contraction. An A has its original degree. A T with external degree two contains exactly one degree-two vertex of \(B\); a T of external degree three contains none. A D has degree two and both its poles have degree three in \(B\). Thus, unless there is just one unit, the number \(b\) of degree-two vertices of \(B\) is the number of degree-two units of types A and T, **not** counting D.

Insert the units one at a time. At each insertion the new comparisons consist of the unit's internal comparators and the \(m\) incoming ordinary edges to earlier units. Divide the weighted code count by \(3\) for each anchor and subdivision vertex introduced. The normalizer at this step is \(3^{s+m}\) with \(s=1,6,9\) for A,T,D respectively. At the end, three times the resulting normalized count lower bounds the ratio to the desired \(3^{|V(\operatorname{Sub}B)|-1}\).

The following are lower bounds on the **ratio of total weighted counts**, before this normalization, between consecutive prefixes:
\[
\begin{array}{c|rrrr}
 &m=0&m=1&m=2&m=3\\ \hline
 A&1&7&68977/1921&79\\
 T&231&1617&99069/11&30513\\
 D&9675&67725&347595&-
\end{array}                                                    \tag{1}
\]
To see how to verify them, record from each old feasible word the reachability preorder on the old ports involved. Bidirectional reachability means tie, one-way reachability means strict, and no path in either direction means incomparable. This is a sufficient summary: every old path between ports can be replaced by its comparison and conversely. In particular a strict cycle after insertion is detected exactly by these comparisons and the new edges, since a strict old path is precisely one-way reachability. Coincident old ports can be treated as distinct labels tied from the outset. One-way comparisons may pass through old vertices that are not ports.

For zero, one and three inputs, enumerate the consistent letters on the new edges for each old preorder and take the minimum; for two inputs the answers according as the two old ports are incomparable, strictly comparable, or tied are
\[
 h_A=(49,33,25),\qquad h_T=(11319,9207,7527),\qquad
 h_D=(474075,407835,347595).
\]
This already gives the D row. For A and T, **the two old input anchors \(x,y\) are distinct**: for A by simplicity of the original graph, and for T because a common neighbor of two triangle vertices would produce a diamond.

For these last two entries delete \(x,y\) from the comparator graph of the preceding prefix, fixing all letters on the remainder. Restore the edges incident with \(x,y\), and compute the weighted sum of the three possible reachability types between \(x,y\) after restoration. Precisely, if their masses are \(a_0,a_1,a_2\), the ratio of the two total counts in this conditioned class is \(\sum a_i h_i/\sum a_i\). All internal triangle letters used earlier are genuine individual comparators, not a restriction to a subset of triangle codes. The diamond comparator itself was chosen with the same four-letter consistency rule. So restoring in this new order does not change the measure on old codes. The comparison test on this restoration again needs only the preorder on the outer ends of the restored edges, allowing repeated outer ends by tying labels.

* If \(x,y\) are not adjacent, each can have zero, one or two old ordinary external comparisons, or just a single diamond comparison. Indeed each has a future incidence, and a diamond pole has only its diamond comparator and one external edge.
* If they share an ordinary comparison, each has at most one other old comparison, necessarily ordinary. This case is impossible for A because it would be in a triangle.
* If they share a diamond comparison neither can have another old comparison.

There are at most four outer labels. The following scan proves (1), including the exact minima of the conditioned ratios. Codes 0,1,2,3 stand for free, forward, backward and tie. A row is a bit set in the reflexive reachability matrix; a strict step is illegal precisely if its head can reach its tail.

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
d=(2145,3390,3390,750)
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
# (m, internal comparators, 0-input, 1-input, 2-input vector, min 3-input)
data=[(1,[],1,7,(49,33,25),79),
      (3,[(0,1,c),(1,2,c),(0,2,c)],231,1617,(11319,9207,7527),30513),
      (2,[(0,1,d)],9675,67725,(474075,407835,347595),None)]
def kind(T,x,y): return ((T[x]>>y)&1)+((T[y]>>x)&1)
for m,E,a,b,h,g in data:
    for n in range(3+(g is not None)):
        A=[(i+n,j+n,W) for i,j,W in E]+[(i,n+i%m,c) for i in range(n)]
        L=[]
        for R in orders(n):
            z=sum(q for T,q in extensions(R,m,A)); L.append(z)
            if n==2: assert z==h[kind(R,0,1)]
        if n!=2: assert min(L)==(a,b,None,g)[n]
# Restore two predecessor anchors; i=-1 denotes a single d comparator.
def restore(i,j,W):
    n=abs(i)+abs(j); x=n; y=n+1
    E=[(r,x,d if i<0 else c) for r in range(abs(i))]
    E+=[(r,y,d if j<0 else c) for r in range(abs(i),n)]
    if W: E.append((x,y,W))
    for R in orders(n):
        a=[0,0,0]
        for T,q in extensions(R,2,E): a[kind(T,x,y)]+=q
        for k in range(2):
            h=data[k][4]
            yield k,Q(sum(p*q for p,q in zip(a,h)),sum(a))
mins=[10**9,10**9]
for W in (None,c,d):
    sizes=range(-1,3) if not W else (range(2) if W==c else [0])
    for i in sizes:
        for j in sizes:
            if i>j: continue
            for k,q in restore(i,j,W):
                if k==0 and W==c: continue
                mins[k]=min(mins[k],q)
assert mins==[Q(68977,1921),Q(99069,11)]
```

## 3. Ordering a block

For each type write \(f,\alpha,\beta,\gamma\) for the corresponding normalized entries of (1). The following inequalities are direct substitutions:
\[
\begin{gathered}
 f\ge .31,\quad \beta\ge1.32,\qquad
 \alpha\ge\theta:=.73,\quad
 \alpha_A\beta_A>1.03,\quad\alpha_T\beta_T>1.01,\\
 \gamma_A=79/81>.97,\qquad \gamma_T>1.55,\qquad
 f_D>.49,\quad\alpha_D>1.14,\quad\beta_D>1.96 .
\end{gathered}                                                    \tag{2}
\]
All terminating decimals denote exact rationals. We prove that the ratio to \(3^{|V(\operatorname{Sub}B)|-1}\) is strictly greater than
\[
  \begin{cases}
  1,& b=0,\\
  \theta^{b-2},& b\ge1.
  \end{cases}                                                     \tag{3}
\]

If there is just one unit, T has \(b=3\) and ratio at least \(3f_T>\theta\); D has \(b=2\) and ratio at least \(3f_D>1\). The complete graph case has already been checked.

In all other cases the contracted multigraph is connected and bridgeless of maximum degree three. It has no cut vertex, since each component after such a deletion would have to meet at least two incident edges. Use an order with specified adjacent first and last units and with each interior unit having both earlier and later neighbors. To obtain it, start from a cycle through their edge (a parallel pair counts as a cycle), going the other way round from first to last. Every remaining component has two distinct old neighbors, so insert a path with new interior between two such neighbors in the existing order, repeating until done. The assertion for two units is immediate.

Suppose first \(b=0\). Average the logarithmic bounds from this order and its full reverse: the **same final count** is bounded from below by either product and thus by their geometric mean. Each interior degree-three unit contributes at least \(\sqrt{\alpha\beta}>1\), and each interior D contributes \(\alpha_D>1\). A degree-three end contributes \(\sqrt{f\gamma}\); an end D contributes \(\sqrt{f_D\beta_D}\). If there is a T or D, make one such an end; by (2) the two end factors together with the overall factor three already exceed one, since
\[
 3\sqrt{(.31)(.97)(.31)(1.55)}>1 .
\]
If all units are A there are at least four, since the original graph is simple cubic. Two interior gains suffice: the total ratio is at least \((79/81)(1.03)>1\). Here the exact comparison is \(79\cdot103>8100\).

Now suppose \(b\ge1\). End the order at a degree-two unit \(t\) of type A or T. If both edges there go to the same unit, there are just two units by bridgelessness; the other unit has degree two as well. If it is of type A or T, \(b=2\) and the ratio exceeds \(3(.31)(1.32)>1\); if D, \(b=1\) and the ratio exceeds \(3(.49)(1.32)>1/\theta\).

Otherwise let \(p,q\) be the two distinct neighbors of \(t\), and start the order at \(p\). Its penultimate unit must be \(q\), as only a neighbor of \(t\) can be penultimate. Compare with the order reversing **only the part before \(t\)**. In both, \(t\) gives \(\beta_t\). Every other unit except \(p,q\) has complementary earlier counts in the two orders, so contributes at least one if degree three or D, and at least \(\theta\) if degree two of type A or T. Each of \(p,q\) is first once and penultimate once. The geometric-mean contribution is thus at least
\[
 \sqrt{(.31)(1.32)}>.63\quad\text{if degree three},\qquad
 \sqrt{(.49)(1.14)}>.63\quad\text{if D},\qquad
 \sqrt{(.31)(.73)}>.63\,\theta\quad\text{otherwise}.
\]
It follows that the ratio is greater than
\[
 3(1.32)(.63)^2\theta^{b-1}>\theta^{b-2}.
\]
This proves (3).

## 4. Bridge tree

Separate out every bridge of \(H\). Each remaining component is either a singleton or bridgeless with degrees two and three, hence 2-connected by the same cut-vertex argument. The polytope after subdivision is a Cartesian product of the potentials on these components and two intervals per bridge: potentials modulo constants glue uniquely after choosing independent differences along the bridge paths, since the contracted graph is a tree. The face count and Kalai target are multiplicative, with ratio exactly one on each such interval.

Let \(k\) be the number of nonsingleton components and \(h\) the number of singletons. Since the minimum degree is two, \(k\ge1\); each singleton spends at least two of the tree incidences. In the case of just one component with \(b=0\) the proof is complete. Otherwise every nonsingleton component has \(b\ge1\). Its degree-two vertices come either from a bridge incidence or from genuine degree-two vertices of \(H\). Consequently
\[
  \sum b\le 2(k+h-1)-2h+2=2k.
\]
Multiplying (3) gives strict Kalai, as claimed.

This is a proof for the indicated once-subdivisions, not a transfer from an arbitrary graph to its subdivisions or back. Unlike a method requiring all anchors to be in a common height interval of length one, the diamond enumeration deliberately allows its two internal original vertices to leave that interval.
