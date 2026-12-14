# Transitive closure intersected with pure Datalog is not positive existential transitive closure

See the [review report](../../../review/reports/r319.md) for proof scope and prior work. Martin Grohe asked at [Luminy 1995, §4.2, pp. 19–20](https://logic.rwth-aachen.de/Research/AlMoTh/problems.pdf#page=25) whether
$$
 \mathrm{TC}\cap\mathrm{Datalog}=\mathrm{pos}\exists\mathrm{TC}
$$
on finite structures. Here TC means first-order logic with transitive closure of definable relations on tuples, and Datalog is pure, with neither negation nor disequality. The right side uses atoms, conjunction, disjunction, existential quantification and transitive closure, with no negative occurrences.

**Theorem.** There is a Boolean query on finite simple undirected graphs, with no built-in predicates or constants, in both TC and pure Datalog but not in $\mathrm{pos}\exists\mathrm{TC}$.

The circuit obstruction is a theorem of Grigni and Sipser on the dual of undirected connectivity. The logical issue is implementing a positive iteration over all possible intermediate vertices without assuming an order. We use an input relation that is **not promised** to be an order or even a function. Its complete walks either give a positive certificate of inconsistency, or yield an exact finite line after quotienting. The two definitions agree on all inputs. We first give the separation in a small relational vocabulary, then transfer it to simple graphs.

## 1. Getting a line without a promise

Use unary predicates $F,L$ and binary relations $S,E$, all arbitrary. Call a directed $S$-walk from any $F$-point to any $L$-point complete; allow length zero. A vertex is live if it is on a complete walk. This means reachability from $F$ and reachability to $L$, both allowing zero steps.

On live vertices define $Q(x,y)$ to mean that there are walks of the same length from possibly different $F$-points to $x$ and $y$. This is reachability from $F\times F$ in the product relation
$$
 (u,v)\longrightarrow(u',v')\quad\text{if}\quad S(u,u')\land S(v,v').
$$
Call the input bad if
$$
 \exists x\,y\,z\ \bigl(Q(x,y)\land L(x)\land S(y,z)\land {\rm Live}(z)\bigr).
 \tag{1}
$$
All these tests are definable both by positive existential TC and by pure Datalog. For instance start a binary relation with the pairs in $F\times F$ and close it under the product step, finally restricting to live endpoints. The live predicate uses forward and backward closures of the marked sets.

Badness is exactly the existence of two complete walks of different lengths. For unequal lengths, synchronize the shorter with the prefix of the longer and take its next step; conversely (1) supplies a longer completion through $z$.

In the absence of a complete walk the query will be false. On bad inputs it will be true. In the remaining case let $m$ be the common complete length. Every live $x$ has a unique depth $i$ from $F$, since any two prefixes ending there can be followed by the same suffix to $L$. Every depth $0,\ldots,m$ occurs, and $Q$ is exactly equality of depth. A live $S$-edge advances one depth; the live $F$- and $L$-points have exactly the first and last depths respectively, and every live vertex at either endpoint depth has the corresponding mark. This last assertion follows by taking a complete walk through that vertex.

Work with representatives of the depth classes. All the following relations are restricted to live points, and are again definable positively in both formalisms:

* $\mathrm{Next}(x,y)$ holds if some $S$-edge goes from the class of $x$ to the class of $y$, using $Q$ to change representatives.
* $\mathrm{Diff}(x,y)$ is positive-length $\mathrm{Next}$-reachability in either direction. On the quotient this is just inequality, but **no** disequality literal is used.
* $B(x,y)$ holds if some $E$-edge in either direction joins the two classes, again using $Q$.

Thus $\mathrm{Next}$ is the successor on the line $0,\ldots,m$ lifted to all representatives. Think of $B$ as marking undirected pairs to delete from a complete graph on the line.

## 2. Two definitions

On a nonbad input with a complete walk, let the query be true if the first and last depth classes are **disconnected** after these deletions. A TC definition is immediate: use the negation of reachability from a live first to a live last point with steps
$$
 \mathrm{Diff}(x,y)\land\neg B(x,y).
$$
For the reachability test include also the possibility that the endpoints are $Q$-equivalent, to handle the one-point line. The relation between two classes is complete or empty, so this representative test is exact. Combine with the two exceptional cases from Section 1.

For the Datalog definition let $I(x)$ and $J(x)$ abbreviate live first and live last, respectively. Define
$$
 N(x,y):=\mathrm{Diff}(x,y)\land B(x,y).
$$
On the line this says that no walk of length zero or one joins the classes. Use the following positive rules, writing heads on the left. The notation $\mathrm{Ans}$ denotes a Boolean output.
$$
\begin{aligned}
 C(t,x,y)&\gets I(t), N(x,y),\\
 C(t,x,y)&\gets \mathrm{Next}(s,t), C(s,x,y), C(s,x,t),\\
 C(t,x,y)&\gets \mathrm{Next}(s,t), C(s,x,y), C(s,t,y),\\
 \mathrm{Ans}&\gets \mathrm{Bad},\\
 \mathrm{Ans}&\gets I(x), J(y), C(y,x,y).
\end{aligned}
\tag{2}
$$
All auxiliary predicates use the positive rules of Section 1. If there is no complete walk there are no live points and neither answer rule fires. If the input is bad the first answer rule suffices, whatever else the program does.

In the remaining case the first three rules are the dual of the Warshall recurrence. At depth $i$ of $t$, $C(t,x,y)$ means no walk from the class of $x$ to that of $y$ with all internal vertices in $\{1,\ldots,i\}$. At $i=0$ this is $N$. To pass to $i>0$ the previous obstruction must hold and in addition at least one of the two previous legs through $i$ must be obstructed. Indeed an existing walk can be shortened to a simple path (or the zero walk), so $i$ need be used only once. This gives exactly the two recursive rules. Induction is legitimate for the least fixed point since on this input every recursive step advances one depth and the facts are invariant under changing representatives. Omitting 0 as an internal vertex does not affect a path starting at 0. Thus the last rule computes the desired disconnection, also when $m=0$. No rule uses negation or disequality.

## 3. Why positive existential TC cannot do this

For every fixed positive existential TC formula on $N$-element structures there are polynomial-size monotone circuits of depth $O(\log N)$ computing it, with AND gates of fan-in at most two and arbitrary OR gates. Make gates for all assignments to subformulas. Existential quantification is a large OR. For a transitive closure on $r$-tuples, with any additional parameters fixed by the assignment, use Boolean matrix squaring with an OR of binary ANDs per entry. Repeatedly replace a relation by its union with its square. At most $\lceil\log_2(N^r)\rceil$ steps suffice since a shortest nonempty walk has length at most $N^r$ whenever one exists. Equality and any reflexive-closure convention use constants. Formula size, nesting and tuple arity are fixed, giving the bounds. The same proof even permits negative equality tests, which do not depend on the input relations.

Now use a genuine successor line with $n$ vertices, and the two unary endpoint marks. For each unordered pair $\{i,j\}$ use an independent bit $b_{ij}$ for $E(i,j)$ in a chosen orientation, setting other entries to zero. On these inputs the query is
$$
 f_n(b)=1-\mathrm{USTCONN}_n(1-b),
 \tag{3}
$$
where $\mathrm{USTCONN}$ is undirected connectivity between the two specified vertices. A positive existential TC definition would yield the monotone circuits above for $f_n$. Interchange AND and OR and swap constant 0 with constant 1, leaving the input variables positive. The resulting circuits compute $\mathrm{USTCONN}_n$, now with OR gates of fan-in at most two and polynomial fan-in AND gates. This contradicts the $\Omega((\log n)^2)$ depth lower bound of [Grigni and Sipser, *Monotone Complexity*, Theorem 3.2 and Corollary 3.3](https://cs.emory.edu/~mic/papers/4.pdf#page=12). It is important here that the large fan-in is on the AND side **after** dualization.

## 4. A single undirected graph relation

We include the transfer because on simple graphs the input has neither order symbols nor even separate slots for the two binary relations. It suffices to interpret $F,L,S,E$ by fixed positive existential first-order formulas in a graph, with exact interpretation on graphs encoding the particular inputs of (3). On other graphs, simply apply the query of Sections 1–2 to whatever structure is interpreted. The interpretation need not test that an encoding is legal.

**Markers.** Take a fixed family of pairwise homomorphically incomparable finite connected simple graphs, one for each of the finitely many roles below and one helper. Each can be taken to be a core of minimum degree at least two. To see existence, choose graphs with strictly increasing chromatic numbers starting at three or higher, each with girth larger than every preceding shortest odd cycle. High chromatic number and girth are simultaneously possible: for fixed $g,r\ge3$ use an $M$-vertex random graph with edge probability $M^{-1+1/(2g)}$. The expected number of cycles of length at most $g$ is $O_g(\sqrt M)$, whereas the probability of an independent set of size $\lceil M/(2r)\rceil$ is at most
$$
 2^M\exp\left(-M^{-1+1/(2g)}\binom{\lceil M/(2r)\rceil}{2}\right)=o(1).
$$
Delete one vertex from each short cycle in a realization with fewer than $M/4$ such cycles and no such independent set. The remainder has chromatic number greater than $r$ for large $M$. Pass to a smallest induced subgraph of that chromatic number. It is connected with minimum degree at least two and every endomorphism is injective, since a proper image would have smaller chromatic number. A homomorphism from a later marker into an earlier one is ruled out by chromatic number, and one in the opposite direction by the odd closed walk obtained from a shortest odd cycle of the earlier marker.

Choose one root in each marker. Let $D$ be a fixed integer larger than all their diameters, and let $P(x,y)$ be the positive existential assertion of an undirected walk of length exactly $D$. For role $i$ let $H_i(x)$ be the canonical positive existential formula for a homomorphism of its marker sending the root to $x$: introduce one variable per other vertex and require just the marker edges. Use $*$ for the helper role.

**Encoding.** Make one main role vertex for each element of the input. Represent an $F$- or $L$-mark by an adjacent private vertex of the corresponding role. For each directed $S$-edge $x\to y$ use a fresh path of roles
$$
 x\;-\; S_{\rm out}\;-\; S_{\rm in}\;-\;y
$$
with its two internal vertices private, and similarly with two separate roles for $E$. So far this is an ordinary colored incidence graph. Now replace each role vertex by a copy of its marker and each adjacency by a length-$D$ path between the marker roots. Attach to every such marker a private helper marker by one more length-$D$ path between roots. All path interiors are disjoint and new. The resulting graph is simple and uncolored.

In these graphs the image of any marker homomorphism lies inside a single copy of that same marker. Indeed the image is connected with diameter at most the source diameter in the ambient graph. It cannot meet two marker copies, since distinct copies are at distance at least $D$. It has to meet one, since outside the markers are only disjoint path interiors and the source is nonbipartite. The part it can meet consists of that copy with paths attached at its root. This subgraph retracts onto the copy by folding the attached paths alternately onto the root and a neighbor. Composing with the retraction gives a homomorphism to that marker, so incomparability forces the same marker type and the core property makes the composition injective. The original homomorphism is therefore injective as well. Its image has minimum degree at least two within the image edges, and cannot use any of the pendant paths, by taking a furthest used vertex on one of them.

Consequently
$$
 H_i(x)\land\exists y\,\bigl(H_*(y)\land P(x,y)\bigr)
 \tag{4}
$$
recognizes exactly the roots of role $i$ on the encoding: reaching a helper from a nonroot would first cost a further positive distance to the root. Between roots of distinct roles, $P$ holds precisely for adjacent roles in the incidence graph, since nonadjacent roots are at distance at least $2D$. Thus (4) supplies the main domain and all other roles. Read a unary mark by one such adjacency to its role, and a directed binary edge by the indicated chain of three such adjacencies with the two correct internal roles. These formulas are all positive existential. They still work with any extra isolated vertices.

**The graph query.** Interpret by these formulas, using the main domain for the universe and restricting the four interpreted predicates to it. An empty domain gives no complete walk. TC is closed under this substitution by guarding variables and transitive-closure steps by domain membership. Pure Datalog likewise implements the interpretation by extra nonrecursive positive rules and uses the resulting relations in (2). This proves membership on **all** simple graphs.

For the lower bound encode the honest lines from Section 3 on a graph universe of size polynomial in $n$ independent of $b$. Reserve space for every possible $E$-edge gadget, including its private markers and paths. When $b_{ij}=0$ omit all edges of that gadget, leaving its private vertices isolated. Every graph adjacency is then a constant or one positive input bit, even for the variable gadgets' private marker edges. The interpreted structure is exactly the line with the chosen deletions. A positive existential TC formula on graphs would therefore give the same monotone circuit upper bound for (3), by substitution of constants and input bits. The contradiction of Section 3 proves the theorem. $\square$

## References

* M. Grohe, [Luminy 1995 open problems, §4.2](https://logic.rwth-aachen.de/Research/AlMoTh/problems.pdf#page=25), pp. 19–20. The logic and positivity conventions are specified there.
* M. Grigni and M. Sipser, [*Monotone Complexity*, §3](https://cs.emory.edu/~mic/papers/4.pdf#page=10), in *Boolean Function Complexity*, [Cambridge University Press (1992)](https://doi.org/10.1017/CBO9780511526633.006). In particular see [Corollary 3.3](https://cs.emory.edu/~mic/papers/4.pdf#page=12).
