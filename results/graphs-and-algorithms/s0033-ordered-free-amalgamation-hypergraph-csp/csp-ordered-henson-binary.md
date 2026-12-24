# A mask dichotomy for binary CSPs of the ordered Henson graphs

Fix an integer $m\ge3$. Let $H_m^<$ be the Fraïssé limit of all finite linearly ordered simple graphs omitting $K_m$. Consider a finite relational language $\Gamma$ of unary and binary parameter-free first-order relations of $H_m^<$, **including** strict order $<$ and graph edge $E$ as relations. The theorem below gives an explicit P/NP-complete classification of every such language. We do not classify unnamed relations or arities above two.

A binary relation is determined by five possible atoms, namely equality and, for each strict direction of the order, edge and nonedge. Say that a strict direction is *present* if either of its atoms occurs in the relation, and that a present direction is *edge-only* if its nonedge atom does not occur. Call the relation obstructing if it has either property:
 
* **Hinge:** both strict directions are present and exactly one is edge-only.
* **Weak edge:** equality occurs and at least one present strict direction is edge-only.

**Theorem.** $\operatorname{CSP}(\Gamma)$ is NP-complete if a binary relation in $\Gamma$ is obstructing. It is polynomial-time solvable otherwise.

## 1. Polynomial time without an obstruction

The base structure is homogeneous, transitive, and realizes every one of the five binary atoms. Thus unary relations are vacuous or inconsistent. A solution can be certified by a partition into equality classes, a total order on the classes and a simple $K_m$-free graph on them. Every such certificate embeds in $H_m^<$; for fixed $m$ its verification is polynomial time.

Masks without either obstruction remain so under transpose and intersection. For the hinge, if both directions survive intersection, each factor had both; any factor omitting a nonedge atom omitted both. For the weak edge, if equality and a strict direction survive, every factor allowed both and hence allowed the nonedge atom in that direction.

Keep a mask on each ordered pair of distinct current variables. Intersect the input masks and their transposes, orienting pairs as appropriate. Self-constraints are tested on equality. For any two distinct variables $x,y$, put an arc $x\to y$ when the mask forbids $x>y$. A strongly connected component of this directed graph must take a single value in any solution: each arc expresses a weak inequality. Identify all variables in a nontrivial component, rejecting if one of its internal masks forbids equality, and intersect the resulting masks. Reject an empty mask and repeat until no nontrivial component remains. This terminates in at most the initial number of variables.

Take any topological ordering of the remaining acyclic arcs, with all variables distinct. If a direction is forbidden on a pair, the reverse inequality arc prevents choosing that direction. A pair with neither direction would already have been collapsed or rejected. For the chosen strict directions, use nonedge whenever allowed. Every resulting edge is forced in **every** solution, including solutions with additional equalities: when both directions are present, neither can admit nonedge by absence of a hinge; when only one is present, that direction is always used in a distinct realization. In either case equality is unavailable by absence of a weak edge. Thus if the forced graph contains a $K_m$, all those vertices must already take distinct values and form a forbidden clique. If it does not, the chosen injective ordered graph is a certificate. This proves the algorithm.

## 2. A hinge encodes Betweenness

Use [Opatrny's total ordering problem](https://doi.org/10.1137/0208008): on a finite set with specified triples $(x,y,z)$ of distinct labels, is there a total order in which $y$ strictly lies between $x,z$ in each triple? This problem is NP-complete. We may identify all original labels with CSP variables, as any assignment satisfying all strict betweenness constraints induces a weak order whose ties can be refined freely.

Transpose the hinge $R$ if needed so that backwards strictly ordered pairs must be edges, while forwards strictly ordered pairs may be nonedges. To enforce that $y$ exceeds at least one of $x,z$, introduce private proxies $a,b,c$ and require
$$
 x<a,\qquad z<b,\qquad c<y,\qquad
 E(a,b),\qquad R(a,c),\qquad R(b,c).
$$
Add $m-3$ private vertices forming a clique, joined by $E$ to all three proxies. If $c$ were strictly below both $a,b$, the two hinge constraints would make the proxies a triangle, creating a $K_m$. Thus $c\ge a$ or $c\ge b$, which implies $y>x$ or $y>z$, even if the mask allows equality or an actual assignment identifies some labels. Conversely when $y>x$, place $x<a<c<y$ and place $b>z$ anywhere distinct from the other proxies; when $y>z$ use the other endpoint. At least one hinge constraint is now forwards, so it can be realized by a nonedge and the private graph is $K_m$-free.

The mirrored gadget enforces $y<x$ or $y<z$: use $a<x,b<z,y<c$, an edge $E(a,b)$, the hinges $R(c,a),R(c,b)$, and the same padding clique. Together these two gadgets impose strict betweenness. Conversely, fix a satisfying total order; take all proxies distinct near their required positions (using a dense order), and realize each separate private graph as described. There are no required edges between distinct graph gadgets or incident to original labels; take all such pairs to be nonedges. The result is a legal finite ordered graph. This is a polynomial reduction for every $m\ge3$.

## 3. A weak edge encodes 3-SAT

Assume no hinge is available, since otherwise §2 applies. A weak-edge relation $R$ is then either $E\cup{=}$ or, after transposition, exactly “equal, or increasing and adjacent.” In either case the following single construction works.

A Boolean choice consists of $a,x,b$ with $a<b$, $E(a,b)$, $R(a,x)$, and $R(x,b)$, plus a private clique of $m-3$ vertices joined to $a,x,b$. If $x$ is distinct from both endpoints, the three make a triangle, so the attached clique gives a forbidden $K_m$. Hence $x=a$ or $x=b$. Either choice gives a legal graph, and $x$ is ordered by its chosen endpoint. The two increasing pairs $(a,x)$ and $(x,b)$ each have weak inequality from first to second. Exactly one is *active*, with strict inequality; the other is equal. They encode opposite values.

Give each variable a master Boolean choice and each literal its own occurrence choice. To synchronize $x\in\{a,b\}$ with $y\in\{c,d\}$ in the same orientation (first with first or second with second), require $E(x,y)$. Add a private clique of $m-3$ vertices joined to $a,d$, together with one more private vertex adjacent to $a,d$ and all these clique vertices. Equivalently, add a private $(m-2)$-clique joined to $a,d$. Add a separate such gadget for $b,c$. If $x=a,y=d$, the edge $E(x,y)$ closes a forbidden $K_m$ in the first gadget; if $x=b,y=c$, it does so in the second. If both choices agree, the auxiliary pairs $a,d$ and $b,c$ are nonedges in the intended solution. Their pads cause no $K_m$. All synchronizing constraints are graph constraints, not order constraints.

In a clause, choose at each of its three occurrences the increasing pair $(u_i,v_i)$ that is active if and only if its literal is true. Add $u_i<v_{i+1}$, with indices modulo three. If all three literals are false, all three pairs are equal, giving a strict cycle. If any literal is true, the added inequalities together with the private endpoint orders are acyclic: the only possible cycle would follow the three clause links and pass in each occurrence from $v_i$ to $u_i$, which is impossible in an active pair. The other actual endpoint of an inactive occurrence is attached internally to its pair's one value by just the one endpoint-order constraint, and has no external order arcs. Thus each satisfied clause can realize its order independently of all other clauses and of the masters.

Given a satisfying assignment, keep all actual endpoint and pad vertices distinct except the selected equalities within the Boolean choices. Put in the required edges and no others. A clique involving a pad is confined to its own gadget, where it has at most $m-1$ vertices by the chosen equalities or the nonedge of a forbidden corner. Among nonpad vertices, each Boolean choice is a single edge; the only edges between choices are the single synchronization edge per master–occurrence pair. The graph of choices is a union of stars, and the single connecting edges create no triangle across choices. Hence this finite ordered graph is $K_m$-free. Conversely every CSP solution chooses consistent Boolean values and satisfies each clause by the order-cycle argument. This is a polynomial reduction for every $m\ge3$.

## 4. Scope and prior work

[Bodirsky, Martin, Pinsker and Pongrácz](https://arxiv.org/abs/1602.05819) proved the dichotomy for every finite first-order reduct of each **unordered** Henson graph, with no arity bound. They use the ordered Henson graph as a canonization tool, but order is not a relation of the classified templates. The question here is different: order is present in the input language and can interact with the edge and nonedge orbit atoms. The random ordered graph has no forbidden clique, so graph choices after a consistent strict order do not give these clique obstructions. A targeted search did not find the ordered binary mask dichotomy. This is not a priority certification. The unnamed and higher-arity cases are not claimed here.
