# All first-order reducts of the generic unbounded plane hierarchy

**Theorem.** Let $P_\infty=(D;C,<)$ be the countable homogeneous limit of finite rooted plane leaf diagrams, with arbitrary finite outdegrees and convex leaf order. For every finite-signature parameter-free FO reduct $A$ of $P_\infty$, with no distinguished relation required and no arity bound beyond finiteness, $\operatorname{CSP}(A)$ is in P or NP-complete.

Dependencies are [plane unbounded cuts](csp-plane-unbounded-cuts.md), [plane unbounded sorted](csp-plane-unbounded-sorted.md), [plane unbounded refinement](csp-plane-unbounded-refinement.md), the binary unnamed proof for the Jordan and pp chart arguments, and the separately proved unordered unbounded dichotomy [phylogeny unbounded](csp-phylogeny-unbounded.md). This result is for the plain unbounded plane age; it does not assert the corresponding unnamed statement for arbitrary finite slot-labelled ages.

## 1. Enumeration of invariant structures

Membership in NP follows from the finite ordered leaf diagram certificate. By the cuts companion's avoidance reduction we can assume no finite old pattern is avoidable and all $H=\operatorname{Aut}(A)$ orbits are pp, where $G=\operatorname{Aut}(P_\infty)\le H$. As in [plane binary unnamed](csp-plane-binary-unnamed.md) §§1–2, this is a primitive group (transitive on unordered pairs) with a primitive proper Jordan set (an old full child, whose internal plane automorphisms extend by the identity). High homogeneity would allow every finite sample to be moved into a full fan of the same size, avoiding any resolved triple. Thus [Adeleke–Neumann, Theorem 5.4](https://doi.org/10.1112/jlms/53.2.209) applies: a dense semilinear order, betweenness, C-relation or D-relation is invariant. The semilinear order gives one of the two old order directions. The dense alternatives have a nonempty table on distinct arguments, by the B5, C4/C7, D4/D6 checks in the binary proof.

Use the coding of that proof: for B or C choose the center or outgroup index 0,1,2 on an increasing triple, 3 for none; for D use 0 unresolved and 1,2,3 for the splits $ab|cd,ac|bd,ad|bc$ on $a<b<c<d$. Index the triple shapes by $F,L,R$ in this order. Index the quartet shapes by
$$
(abcd),\ (ab(cd)),\ (a(bc)d),\ (a(bcd)),\ (a(b(cd))),\ (a((bc)d)),\
((ab)cd),\ ((ab)(cd)),\ ((abc)d),\ ((a(bc))d),\ (((ab)c)d).
$$
Symmetry and exclusion make these records unambiguous. Check B3 and C3 on the eleven plane quartet shapes and D3 on the forty-five plane quintet shapes, over all permutations of distinct labels. The exact surviving records are
$$
\begin{array}{c|l}
 B&111,\ 333\\
 C&000,\ 002,\ 202,\ 222,\ 302,\ 333\\
 D&00000000000,\ 01301311031,\ 11111111111,\ 11311311331,\ 11331311131 .
\end{array}
$$
The short check below is included for reproducibility. It uses only the third axiom on distinct labels and prunes partial assignments only when all three relevant table entries have been assigned.

Discard all-empty cases. The B record is linear betweenness, and the two extreme constant C choices recover the old order or its reverse by completing a distinguished distinct pair to a triple. The remaining C cases are the old $C$ ($302$) and the two comb refinements $C_L,C_R$ ($002,202$). Each preserves the respective unrooted strict quartet by forgetting the root on the four labels. The D record $11111111111$ recovers linear betweenness by the missing fourth-witness test of the binary proof: $y$ is between $x,z$ iff no distinct $w$ gives $D'(xz|yw)$. The three remaining D records are, respectively, old $D^\circ$ ($01301311031$), $D_L$ ($11311311331$) and $D_R$ ($11331311131$), found directly by suppressing the root if of degree two, after the indicated refinement if any.

## 2. Reduction to a rooted local action

If $H$ preserves linear betweenness, its elements are increasing or decreasing. Its increasing subgroup is either the full order group, making $A$ temporal, or $G$, by the order interval lemma. In the latter case each member normalizes $G$, hence its pullback of old $C$ has one of the listed invariant C tables. Surjectivity and monotonicity force all three possibilities (left and right outgroups and unresolved) to occur, so only $302$ is possible. Thus $H$ preserves old $C$ and hence $D^\circ$. The $D_L,D_R$ alternatives are treated by the separate refinement and purification proof.

Suppose now $H$ preserves $D^\circ$. Use three pins $a<b<c$, $C(c;a,b)$. As in the binary proof, $W=\{a\}\cup\{x\notin\{a,b,c\}:D^\circ(ax|bc)\}$ is the old child containing $a$ at the split of $a,b$: in the unrooted diagram another direction there would give either the wrong split or an unresolved quartet. On $W$ the old rooted predicate is recovered on distinct labels as $C(x;y,z)\iff D^\circ(cx|yz)$ (including the possibility that this quartet is unresolved). Repetitions use equality. The equivalence relation $C(a;x,y)$ on $W\setminus\{a\}$ has as its classes individual old children opposite the path to $a$: two leaves in different sibling directions at a common node with $a$ give a fan, not this predicate. Choose one class $U$. The induced group $K$ of setwise stabilizers of $U$ inside $H_{(a,b,c)}$ satisfies
$$
G_U:=\operatorname{Aut}(U;C,<)\le K\le\operatorname{Aut}(U;C).
$$
Here $U$ is a full old copy and $A|U\cong A$. By the chart lemma of [plane binary unnamed](csp-plane-binary-unnamed.md) §4 any expansion of $A|U$ by finitely many $K$-orbits reduces to $A$. In particular no union of orbits or choice of an actual old child without a chart is presumed pp.

## 3. Infinite direction sets

At any old node $n$ in $U$ its set of children is a copy of $(\mathbb Q;<)$, with the induced direction group of the stabilizer $K_n$ containing, at least in its closure, every increasing permutation of this order. Indeed any ordered finite tuple of distinct directions can be sent to any other increasing tuple of the same size by matching one leaf in each through the old group; to fix $n$ use at least two directions. Equivalent actions occur at every node by $G_U$-transitivity on nodes. By [Cameron's classification](https://doi.org/10.1007/BF01214702) the closure is one of the five groups preserving the order, betweenness, cyclic order, separation, or just equality. The closure has exactly the same orbits on finite direction tuples as the induced group.

**Order.** Every member of $K$ is increasing: carry its action at a split back to that split by an element of $G_U$, then use the order case there. Thus $K=G_U$. The chart permits naming the individual order and increasing triple orbits, and [plane unbounded sorted](csp-plane-unbounded-sorted.md) finishes.

**Betweenness, cyclic order and separation.** In each of these cases one $K$-orbit is the respective strict temporal predicate restricted to tuples that form a full fan at one node (three directions for betweenness or cyclic order and four for separation). For betweenness use $(x,y,z)$ with $y$ between $x,z$. For cyclic order use $x<y<z$ or either cyclic rotation. For separation use $(x,y,z,w)$ with the first and third alternating around the circle with the second and fourth. To verify the orbit claim carry the source node to the target by $G_U$, use the finite direction orbit there, then correct the single leaf in each of the finitely many target children by its old internal group. The respective direction predicates are single orbits: the allowed order patterns are the two orientations for betweenness, the rotations for cyclic order, and rotations and reversals for separation, realized on finite tuples of a countable dense order by reversing or cutting and rotating at a nonrealized cut. Also all ordered distinct pairs form one orbit in each of the three cases.

These single-orbit predicates give NP-hardness by the corresponding temporal problems. For soundness simply read off the leaf order in any solution, since the direction order on every fan agrees with it. Conversely any finite strict linear arrangement of all the variables can be realized in directions of one common node. Enforce pairwise disequality by the distinct-pair orbit. For betweenness use [Opatrný, Total Ordering Problem](https://doi.org/10.1137/0208008); for cyclic order use [Galil–Megiddo, Cyclic Ordering Is NP-complete](https://theory.stanford.edu/~megiddo/pdf/cyc-npc.pdf). Separation gives betweenness by adding one common distinct point $p$ and imposing separation $(p,x,y,z)$ whenever $y$ is required between $x,z$: cut the cyclic order just after $p$. Conversely place $p$ before the linear arrangement. No common-node equality test is required in the target.

**Full symmetric closure.** It is not legitimate to assume the effects at different nodes independent. We localize them. For the cluster $U_n$ at $n$, let $c_1,\ldots,c_s$ be a tuple of distinct directions, and choose distinct fresh directions $d_1,\ldots,d_s$ disjoint from them in any requested relative order. Some $k\in K_n$ arranges the two tuples $kc,kd$ with the same order on their indices, by the full direction action on finite tuples. There is $g\in G_U$ supported on $U_n$ sending the first tuple of directions to the second. To see this, the cluster itself is a rooted clade with a top split: apply an increasing permutation of the child order and choose plane isomorphisms of corresponding old children. Extend by identity off the cluster. Now $k^{-1}gk$ is supported on $U_n$ and sends $c$ to $d$.

Process the finite branching nodes of an arbitrary rooted diagram from the root down. The localized maps realize any requested order of child blocks, preserving earlier choices and disjoint subtrees (deeper choices can still be corrected). A final member of $G_U$ then matches any two copies of the same ordered diagram. Thus $K$ is transitive on all old finite diagrams of fixed unordered rooted shape, including repetitions. It follows that $A|U$ is a first-order reduct of the unordered hierarchy: the finite tables depend only on the unordered rooted diagrams. Forgetting the plane order indeed gives the generic unordered unbounded structure, because every finite unordered extension admits a plane orientation extending a prescribed orientation on the old labels. The unordered unbounded dichotomy applies.

In all branches the chart expansions used for a decision algorithm extend the same-signature language on $U$, and reduce back to $A$ in the hardness direction. This proves the theorem. $\square$

## 4. Finite table check (Python 3.8+)

```python
from itertools import permutations

def trees(i, j):
    if j == i+1:
        yield i
        return
    def fill(p, parts):
        if p == j:
            yield parts
            return
        for k in range(p+1, j+1):
            if p == i and k == j:
                continue
            for t in trees(p, k):
                yield from fill(k, parts+(t,))
    yield from fill(i, ())

def shape(t, A):
    if isinstance(t, int):
        return 'x' if t in A else ''
    parts = [s for u in t if (s := shape(u,A))]
    if len(parts) < 2:
        return ''.join(parts)
    return '(' + ''.join(parts) + ')'

def check(kind):
    n = 5 if kind == 'D' else 4
    forms = [shape(t, range(n-1)) for t in trees(0,n-1)]
    rules = [set() for _ in forms]
    for t in trees(0,n):
        def literal(*A):
            S = sorted(A)
            i = forms.index(shape(t, S))
            b = S.index(A[0])
            if kind == 'D':
                b ^= S.index(A[1])   # 1,2,3 for ab|cd, ac|bd, ad|bc
            return i,b
        for perm in permutations(range(n)):
            if kind == 'D':
                p,q,r,s,v = perm
                rule = literal(p,q,r,s), literal(v,q,r,s), literal(p,q,r,v)
            else:
                p,q,r,s = perm
                rhs = literal(p,q,s) if kind == 'B' else literal(s,q,r)
                rule = literal(p,q,r), literal(p,s,r), rhs
            rules[max(i for i,b in rule)].add(rule)
    def visit(word):
        m = len(word)
        if m == len(forms):
            yield ''.join(map(str,word))
            return
        for z in range(4):
            w = word+[z]
            if all(w[i]!=a or w[j]==b or w[k]==c
                   for (i,a),(j,b),(k,c) in rules[m]):
                yield from visit(w)
    return forms, list(visit([]))

for kind in 'BCD':
    print(kind, *check(kind))
```
