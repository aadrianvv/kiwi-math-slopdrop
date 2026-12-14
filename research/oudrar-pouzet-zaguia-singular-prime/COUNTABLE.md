# Unavoidable substructures of infinite prime binary structures

Research draft. Proposed proofs, pending independent review.

## 1. Statements

Fix a **finite** binary relational signature as in [OPZ, pp. 151–152]. For distinct vertices put $\tau(x,y)$ equal to the full ordered list of relation bits in both directions. Thus $\tau(y,x)=\overline{\tau(x,y)}$ for a fixed involution. Diagonal bits are vertex data. A module is a set $M$ such that $\tau(v,x)$ is constant over $x\in M$ for each outside vertex $v$. A structure is prime if it has no proper module of size at least two; any additional lower cutoff of three or four on the order will be immaterial. Embeddings preserve all relations and nonrelations. The age is the hereditary class of finite induced substructures up to isomorphism.

Two notions of minimality will be used. An **infinite minimal prime structure** is prime and embeds in every prime induced substructure of its own cardinality. A **minimal prime age** has infinitely many nonisomorphic finite primes, but each proper hereditary subclass has only finitely many.

A **ray** here has positions $0,1,\dots$, with each position carrying its vertex data and two types $a_i\ne b_i$. For $i<j$ use one of the following conventions throughout:
$$
 \tau(i,j)=
 \begin{cases}
 b_h & j=i+1,\\
 a_h & j>i+1,
 \end{cases}
 \quad
 h=i\ \text{(earlier default)}\quad\text{or}\quad
 h=j\ \text{(later default)}. \tag{1}
$$
Periodicity refers to all the letter data; unused initial types in the later convention can be filled freely. The earlier rule can likewise be used on $\mathbb Z$.

A **template** consists of finitely many fixed vertices and countably many columns, in the order of the nonnegative integers. Each column has a copy of the same finite set of roles. All increasing partial maps on indices lift to isomorphisms between the corresponding columns over the fixed vertices, preserving the roles. Thus only one-column and ordered two-column tables are needed. Section 2 defines a finite test for **canonical templates**, all of which have exactly two moving roles and at most two fixed vertices.

**Theorem A (unavoidable structures).** Every infinite prime structure of the signature, of arbitrary cardinality, contains a ray or a canonical template as an induced substructure.

**Theorem B (countable minimality).** The countably infinite minimal prime structures are precisely the infinite prime induced restrictions of periodic rays or canonical templates, up to isomorphism. In particular there are at most countably many mutual-embeddability types, and every countably infinite minimal prime structure has minimal prime age.

The last assertion answers the countable case of [OPZ, Problem 4.21], Problem 3 of the 2022 preprint. The unrestricted question uses the **same cardinality** condition, so the countable result is not an affirmative answer to it. A [separate note](PROOF.md) gives counterexamples at singular cardinals. Uncountable regular cardinals are not addressed by these two notes.

**Theorem C (ages).** The minimal prime ages are precisely the ages of canonical templates and the ages given by the earlier rule on uniformly recurrent words on $\mathbb Z$. There are only finitely many template tables for the given signature. In particular two moving roles and two fixed vertices suffice in the template case.

These assertions concern embeddings of infinite structures, not only arbitrarily large finite patterns. For background see [PZ] on minimal prime structures, [CKOS] and [MT] on unavoidable graph patterns, and [OPZ] on minimal prime ages of graphs. Section 7 explains the scope for tournaments.

## 2. A finite template test

For roles $r,s$ write $r_i,s_i$ for their copies in column $i$ and set
$$
 T_{rs}=\tau(r_i,s_j)\ (i<j),\qquad d_r=T_{rr}.
$$
Join distinct roles $r,s$ by a **variation edge** when the three types
$$
 T_{rs},\quad \tau(r_i,s_i),\quad \overline{T_{sr}}
$$
are not all equal. This defines an undirected graph on the roles.

On two roles $r,s$ joined by a variation edge, with fixed set $F$, test for the following cuts. In either cut there must be a partition $F=I\sqcup O$ such that every $f\in O$ sees all moving vertices and all of $I$ by one common type depending on $f$. Additionally, for all roles $u,v$ and $f\in I$ require the corresponding row:
$$
\begin{array}{c|c|c}
 &\text{between columns}&\text{fixed inside}\\ \hline
 \text{suffix}&T_{uv}=d_u&\tau(f,u_i)=\bar d_u\\
 \text{prefix}&T_{uv}=d_v&\tau(f,u_i)=d_u .
\end{array} \tag{2}
$$
The between-column requirement applies also when $I$ is empty. A suffix (respectively prefix) of the columns together with $I$ is then a module. With either cut, a prime induced substructure can meet at most two columns: for three used columns, cut at the middle one so that two are inside and one is outside.

Call the two-role template **canonical** if:

* $|F|\le2$, neither cut works, and every proper subset of $F$ used instead of $F$ admits a cut;
* if $T_{rs}\ne\overline{T_{sr}}$, the same-column type $\tau(r_i,s_i)$ is $T_{rs}$, with the roles in a chosen order $r,s$.

More generally, any two-role template with a variation edge, at most two fixed vertices and neither cut contains a canonical template: minimize the fixed set retaining the absence of cuts. For unequal strict cross types stagger the roles by keeping $r_{2i},s_{2i+1}$ in the new column $i$. This changes only the same-column cross type, and neither the cuts nor the variation edge are lost.

### 2.1. From a module condition to a prime

**Lemma 1.** Suppose a structure has a set $A$ of at least four representatives such that every module containing two of them contains all of them. There is a prime induced substructure containing $A$, also for infinite $A$.

Intersect all modules containing $A$, obtaining a module $M$. A module of the restriction to $M$ is an ambient module. Hence every proper module inside $M$ contains at most one member of $A$. Each vertex of $M$ belongs to a maximal proper module there: the union of a nonempty chain of proper modules is a module and still has at most one representative, so apply Zorn's lemma starting from a singleton. Distinct maximal proper modules are disjoint, since overlapping modules have a module as their union, which here would still be proper as it contains at most two representatives. Choose one vertex of each part, keeping all representatives. A proper nontrivial module among the chosen vertices would lift, by taking the union of the corresponding parts, to a proper module strictly containing a maximal one. This proves the lemma. $\square$

**Lemma 2.** A two-role template with a variation edge and neither cut contains an infinite prime and arbitrarily large finite primes.

Work in the whole template or a long finite segment with its fixed vertices. Say a column is full, mixed or empty according as a module $M$ contains two, one or zero vertices there. Take as representatives $r_i$ with $i=5,11,17,\dots$, stopping in the finite case so at least five columns remain after each.

Suppose $M$ contains two representatives $r_i,r_j$, $i<j$. Then $M$ contains a full column. If $T_{rs}\ne\overline{T_{sr}}$, all intermediate $s_k$ distinguish the pair and belong to $M$. An interior $r_l$ strictly between two of these $s_k$ is then forced too. If the strict cross types agree, the same-column type differs, so $s_i,s_j$ are both forced.

Once there is a full column, no column can be empty. An empty column before a full one gives the suffix row of (2) by comparing its vertices to the full column and to $I=F\cap M$; fixed vertices outside $M$ see both roles and $I$ uniformly. This would give a suffix cut. An empty column after a full one gives a prefix cut in the same manner.

There are at most four mixed columns. Otherwise three have the same membership pattern; the omitted vertex in the middle one would see its partner and the two included copies of that partner in the other columns alike, contrary to the variation edge. Consequently any representative column has full columns on both sides. By the same variation argument it cannot be mixed. Hence every module containing two representatives contains all of them. Lemma 1 finishes the proof. $\square$

**Lemma 3.** A canonical template has minimal prime age. Every infinite prime restriction of it is mutually embeddable with the template and minimal prime.

A prime restriction large enough must contain every fixed vertex by the proper-subset test and the bound of two columns for a cut. If the strict cross types differ, order the moving vertices by column with $r$ before $s$ within each column. Two successive selected vertices of the same role in this order form a module in the restriction: the choice of same-column type makes cross comparisons depend only on this order. Hence the selected roles alternate. Arbitrarily long selections contain arbitrarily many complete new columns in the required order, and infinite selections contain an infinite copy of the moving part.

If the strict cross types agree, call a selected vertex unpaired if its same-column partner is missing. Among the selected vertices of one role, two consecutive unpaired ones form a module, as every opposite role sees them alike. With $m$ complete pairs there are therefore at most $m+1$ unpaired vertices per role when $m$ is finite. Thus large prime restrictions contain many complete columns and infinite prime restrictions infinitely many.

The copies in both arguments include all fixed vertices. By Lemma 2 arbitrarily large finite primes occur, and every finite selection occurs in every sufficiently large prime restriction. This proves minimality of the age. Every infinite prime restriction contains a copy of the entire template, which also proves the assertion about infinite minimality. $\square$

## 3. Profiles of varying pairs

Until the end of Section 4, suppose that an infinite prime ambient structure $R$ contains **no** canonical template. For an arbitrary induced template in $R$ (with any finite number of roles and fixed vertices), choose a common nonprincipal ultrafilter on its column indices and set
$$
 c_r(v)=\lim_{i\to\mathcal U}\tau(v,r_i),\qquad v\in R.
$$
The single index where the arguments might coincide is ignored. The finite type set ensures existence. On vertices of the template this is the eventual value, so $c_s(r_i)=T_{rs}$. For any finitely many ambient vertices and roles all the required limit comparisons hold simultaneously on an infinite subsequence avoiding the chosen vertices.

**Lemma 4.** On each connected component $J$ of the variation graph, one of the following holds.

* **P:** $c_r\equiv d_r$ for every $r\in J$.
* **S:** All functions $c_r$, $r\in J$, agree, with at most one common exceptional vertex $u$. If there is an exception, it is not a moving vertex of the template and
  $$
     c_r(u)=\bar d_r,\qquad c_r(v)=\tau(v,u)\quad(v\ne u,\ r\in J).
     \tag{3}
  $$

**Proof.** Consider any variation edge $r,s$. Keep just these two roles and zero, one or two arbitrary ambient vertices as fixed points, thinning the columns as above. There must be a cut, since otherwise Section 2 yields a canonical template.

If $d_r=d_s$, no fixed vertex with different limit types to the two roles could pass either cut. Hence $c_r=c_s$. Suppose $d_r\ne d_s$. Exactly one direction of cut can work, by the between-column table. In that direction
$$
 P_{rs}=\{v:c_r(v)\ne c_s(v)\}
$$
consists precisely of vertices forced to the inside of a cut whenever used as fixed points. Indeed the inside types differ and are prescribed by (2), and outside types must agree. For $v\notin P_{rs}$ and $w\in P_{rs}$, taking them together as fixed vertices gives
$$
 \tau(v,w)=c_r(v)=c_s(v).
$$
Thus $P_{rs}$ is a module of the **ambient** structure.

For a prefix cut the moving copies of both roles lie in $P_{rs}$, since their eventual comparisons to the pair are $(d_r,d_s)$. By primeness $P_{rs}$ is the entire structure and the functions are constant $d_r,d_s$ respectively. For a suffix cut the moving copies of these two roles are outside $P_{rs}$, so it has at most one vertex. A singleton there cannot be **any** moving vertex of the template: all copies of its role have the same limit pair. This proves equality of the functions apart from that possible exception, with (3) on the edge.

If $J$ has an unequal-default prefix edge, the conclusion P propagates to all of $J$. Indeed an equality edge propagates the constant; equality off a singleton to a constant function forces the neighbouring role's own default to equal that constant by testing on its copies. Thus no unequal-default suffix edge can intervene.

Otherwise all edge equalities hold at every moving vertex. In particular for $s,r\in J$ one has $c_r(s_i)=d_s$. If $u$ is exceptional on any edge, comparing each $s_i$ to $u$ by that edge gives $\tau(s_i,u)=d_s$. Consequently $c_s(u)=\bar d_s$ for all $s\in J$, so $u$ is the exceptional vertex of **every** unequal-default edge of this component. There is at most one, and (3) follows by connectivity. This proves S, including the case of a singleton component. $\square$

**Lemma 5.** No induced template of $R$ can have a role $r$ such that, within that template, every module containing two copies of $r$ contains all copies of $r$.

Indeed take its component $J$ and a tail of all its moving columns beginning after at least two columns. In case P the complement of this tail **within the template** is a module. A tail vertex $t_j$ sees earlier $J$-vertices and fixed points by $\bar d_t$ by the constant profile, and sees all moving vertices outside $J$ by that same type, since no cross-component table varies.

In case S the tail itself is a module after adjoining the exceptional point if it exists and is in the template. An earlier moving $J$-vertex sees the tail by its common limit toward $J$; moving vertices outside $J$ have constant comparisons to each role there regardless of indices, with the same value across those roles. All fixed vertices left outside have equal limits to the roles of $J$. Equation (3) gives the same comparison to the exceptional point when included. In both cases the module contains two copies but omits others, a contradiction. $\square$

## 4. Extracting a ray or a template

A splitter of a pair is an outside vertex seeing the two differently. If all pairs have finitely many splitters, fix $z$ and on the remaining vertices place an arc from $v$ to $w$ for distinct vertices when
$$
 \tau(w,v)\ne\tau(w,z).
$$
Every vertex has finite outdegree. From any start the reachable set together with $z$ is a module and hence is the entire structure. There are arbitrarily long shortest directed paths from the start, and by finite branching and König's lemma there is an infinite path with shortest prefixes. On this path the later vertex sees nonconsecutive earlier ones as it sees $z$ (a forward skip would shorten a prefix), but its predecessor differently. This is a later-default ray.

Otherwise choose distinct anchors $a,b$ and an infinite sequence $X$ of their splitters such that $\tau(a,x)$ is constant on $X$, and likewise $\tau(b,x)$ with a different value. Choose a nonprincipal ultrafilter on $X$. Set
$$
 p(v)=\lim_{x\to\mathcal V}\tau(v,x),\qquad
 v\longrightarrow w\quad\Longleftrightarrow\quad v\ne w\text{ and }\tau(v,w)\ne p(v). \tag{4}
$$
This is a new digraph; the order of the arguments matters. From any root the complement of its reachable set is a module, as each reachable vertex sees every unreachable one by its own default. Thus at most one vertex is unreachable. Call a root **bad** if the finite directed distances from it are unbounded.

### 4.1. The exceptional root

**Lemma 6.** If there is no ray in $R$, every bad root $y$ satisfies
$$
 p(v)=\tau(v,y)\qquad (v\ne y). \tag{5}
$$
Consequently at most one root is bad.

Take the levels of distance from a bad root $y$, keeping arcs advancing exactly one level. A vertex is prolongable if it begins such paths with arbitrarily many steps. The root is prolongable. If prolongable successors could be followed forever, there would be an earlier-default ray: arcs of (4) cannot advance two or more levels. Thus we reach a prolongable vertex $u$ with no prolongable successor.

Take arbitrarily long level-increasing paths out of $u$ and record their first three steps as
$$
 u\longrightarrow r_i\longrightarrow s_i\longrightarrow t_i.
$$
All vertices after $u$ on such paths have finite maximum continuation length. Choose the paths successively so that the triples are disjoint and there are no arcs $r_i\to s_j$ or $s_i\to t_j$ for $i<j$. Indeed take the length beyond the new third step greater than the maximum continuation length at all previously recorded triple vertices. A repetition or one of the specified arcs would give an impermissibly long continuation along the new suffix. Distinct levels are disjoint. Regardless of indices there are no arcs from $u$ to the second or third step, or from the first to any third step.

Let $q\ne u$ be **any** prescribed vertex. Interleave the triples with distinct $x_i\in X$, adding one to each column. Choose a triple avoiding previous $x$'s, and choose $x_i$ outside all columns so far, including its new triple, so that every vertex of the triples chosen so far, and also $a,b,u,q$, sees $x_i$ by its default $p$. This is possible by the ultrafilter, and each previously selected point rules out at most one future triple. Retain infinitely many columns with uniform one-column and ordered two-column diagrams, including vertex data and the three values of $p$ at the triple positions, by infinite Ramsey. Take the column profiles $c$ of Section 3 on these four roles. In particular
$$
 c_x(a)=p(a)\ne p(b)=c_x(b),\qquad c_x(q)=p(q).
$$

Write $A=p(u)$, $B=\tau(u,r_i)\ne A$ (thin for constancy), $D=p(r_i)$, $L=p(s_i)$. The absence of skips and the interleaving give
$$
 \begin{aligned}
 &c_r(u)=B,\qquad c_s(u)=c_t(u)=c_x(u)=A,\\
 &T_{rs}=T_{rx}=D,\qquad T_{st}=T_{sx}=L.
 \end{aligned} \tag{6}
$$
Both $rs$ and $st$ are variation edges, since the corresponding same-column steps are arcs of (4). As $c_r(u)\ne c_s(u)$, the component containing $r,s,t$ has either case P or case S with exception exactly $u$.

In case P the constants of $r,s,t$ are respectively $B,A,A$. Hence $D=L=A$ by (6), and $T_{xr}=B$, $T_{xs}=A$. At least one of $rx,sx$ is a variation edge: otherwise the equal types $T_{rx},T_{sx}$ would be the reversals of the unequal types $T_{xr},T_{xs}$. But now case P would make $c_x$ constant, a contradiction.

In case S, (3) gives
$$
 d_r=\bar B,\qquad d_s=d_t=\bar A,\qquad
 D=c_s(r_i)=\bar B,\qquad L=c_t(s_i)=\bar A.
$$
Moreover $T_{xr}=T_{xs}$ by (3). Again at least one of $rx,sx$ is a variation edge, this time since $T_{rx}\ne T_{sx}$. Thus $x$ belongs to the component and (3) gives $p(q)=c_x(q)=\tau(q,u)$.

The vertex $u$ was chosen from (4) **before** prescribing $q$. Repeating the argument for any $q\ne u$ shows there are no arcs into $u$ in (4). As $u$ was reached from $y$, necessarily $u=y$, proving (5). Two such distinct roots would form a two-point module of $R$ by (5), which is impossible. $\square$

### 4.2. Bounded paths from the remaining roots

Still suppose no ray exists. If $a,b$ are both good (not bad), take them as starting roots. If one is bad, write it as $u$ and take the other as a starting root. Also take a vertex $v$ with $u\to v$ in (4) as a starting root, possibly the same as the other one. Such a vertex exists by badness and is good by Lemma 6.

Choose successively distinct $x_i\in X$ reachable from all chosen roots, taking shortest paths from each to $x_i$. The lengths are uniformly bounded. Each new $x_i$ must avoid all earlier paths, all anchors and starting roots, and be seen by the default $p$ of every vertex of the earlier paths and of $a,b$. This is possible by the ultrafilter and the bound of one unreachable vertex per root.

A record consists of these paths and both anchors. Thin to uniform path lengths and common diagrams of one record and two ordered records including all equalities. This gives a template: if a position in every earlier record equals another in every later one, three records show those positions agree within the middle one; hence they agree throughout and are fixed. Collapse all equalities, keeping the other positions moving. The distinct endpoints give a moving role.

In this template a module containing $x_i,x_j$ for $i<j$ contains all paths in record $i$ back to their starting roots. Indeed each predecessor distinguishes its successor from $x_j$ by (4) and the choice of $x_j$. If $u$ was a bad anchor, the module now contains $v$ and $x_i$; $u$ distinguishes them, since $u\to v$ but $\tau(u,x_i)=p(u)$. Hence the module contains both $a,b$ in every case. Each endpoint sees these anchors differently, forcing all endpoints. This contradicts Lemma 5 and proves Theorem A. $\square$

## 5. Rays and actual infinite embeddings

Every earlier-default ray is prime, as is every tail. Indeed if $i<j$ belong to a module then so does $i-1$ when present, as it distinguishes the pair. Thus any unbounded such module is the whole ray. A finite module with last member $k$ and earlier member $i$ cannot exist: $i$ sees $k+1,k+2$ alike and $k$ does not.

In a later-default ray any module containing $i<j$ contains $j+1$, hence the entire remaining tail. If the defaults $a_j$ are not eventually constant, any earlier outsider would see different types in that tail, so every tail is prime. If the defaults are eventually constant, start beyond the last change. In this ray any proposed last outsider $k$ would see $k+1$ and $k+2$ differently. Thus again we have a ray all of whose tails are prime.

A gap between successive selected positions leaves a module on the later side in an earlier-default ray, and on the earlier side in a later-default ray. Consequently an infinite prime selection must be a tail in the former case, and a tail with at most one extra earlier point in the latter.

**Lemma 7.** If a ray all of whose tails are prime embeds into a strict tail of itself, its letters are eventually periodic.

Let $f$ be the embedding. In the earlier-default case the images of successive tails are tails differing by one point, so $f(i)=i+h$ with $h>0$. This forces repeated letter data by comparing each position with its next two successors and checking vertex data.

In the later-default case the image of the tail from $i$ is a tail with at most one extra earlier point. In particular every position beyond $\max(f(i),f(i+1))$ is in that image. The very next position after the maximum distinguishes this pair. In the source among positions strictly greater than $i+1$ only $i+2$ distinguishes $i,i+1$. Thus
$$
 f(i+2)=1+\max(f(i),f(i+1)).
$$
From index 2 on $f$ is a translation by some $h>0$ (the first two images are distinct positive integers). Comparing each sufficiently late position with its two predecessors and checking vertex data gives eventual periodicity. $\square$

A periodic ray is minimal prime, since every infinite prime restriction contains a tail and shifting by multiples of the period suffices. So is every infinite prime restriction of such a ray: it contains a copy of the full ray, as does each further infinite prime restriction. The analogous assertions for canonical templates follow from Lemma 3.

Conversely, let $R$ be countably infinite and minimal prime. By Theorem A it contains a canonical template or a ray. In the first case it embeds back into an infinite prime restriction of that template by Lemma 2 and minimality, so it is isomorphic to such a restriction. In the second case pass to a ray all of whose tails are prime. The structure $R$ embeds back into its strict tails, so the ray embeds into a strict tail of itself. Lemma 7 gives a periodic tail, into which $R$ again embeds. This proves the classification of Theorem B. In particular the mutual-embeddability types come from only finitely many template tables and countably many periodic words.

## 6. The ages

We give details to ensure that infinite minimality has not been used as a substitute for minimality of an age.

**Lemma 8.** An earlier-default word on $\mathbb Z$ that is uniformly recurrent (each occurring finite factor occurs with bounded gaps) gives a minimal prime age.

Consider a finite factor on $[n]=\{1,\ldots,n\}$. Every module with at least two members contains 1 by the predecessor argument in Section 5. More precisely, if $k$ is its penultimate member and $l$ its last, it has the form $[k]\cup\{l\}$. Suppose this module is proper and $k\ge2$.

* If $l=k+1$, there cannot be two omitted vertices after $l$, since $1$ sees the next two alike and $l$ does not. Thus $l=n-1$ and $a_1=\dots=a_{n-2}=b_{n-1}$ by comparing to the omitted point.
* If $l>k+1$, then $k+1$ is omitted and no further point can be omitted: $1$ would see both omitted points alike whereas $k$ would not. Hence $k=n-2,\ l=n$ and $a_1=\dots=a_{n-3}=b_{n-2}$.

Neither is possible in sufficiently long factors. For nonconstant defaults this follows by uniform recurrence of two letters with different defaults, and for constant defaults by $a_i\ne b_i$. Thus there are no proper modules of size at least three. If a pair is a module contract it to one of its members. A proper nontrivial module of the contraction containing the representative would lift to a proper module of size at least three; one missing it would have been a module missing 1. Both are impossible. This gives arbitrarily large finite primes.

Any finite prime selection of size $n$ contains $n-1$ consecutive positions: after the first gap the entire later part is a proper module, so has at most one point. By uniform recurrence every particular finite factor thus occurs in every sufficiently large prime selection, and every finite selection belongs to some factor. This proves the lemma. $\square$

Periodic earlier-default rays have the same age as their periodic two-sided extensions. For periodic later-default rays reverse the order of finite factors and apply the involution to the types, obtaining the age of an earlier-default periodic word on $\mathbb Z$. The unused type data at the first position of a later-default segment never affect that segment. Hence Lemmas 3 and 8, and equality of ages under mutual embeddability, prove the age assertion of Theorem B.

To prove Theorem C, let $\mathcal C$ be a minimal prime age. Every fixed member occurs in every sufficiently large prime in $\mathcal C$, since otherwise its avoidance would give a proper hereditary subclass with arbitrarily large primes. We can therefore build nested finite primes of unbounded sizes. Their union $R$ is prime (a module containing two points contains every sufficiently late finite prime) and has age $\mathcal C$.

Apply Theorem A. In the template case Lemma 3 yields a minimal prime subage, hence all of $\mathcal C$. In the ray case the finite factors, reversing and applying the involution for later defaults, yield arbitrarily long words of the earlier form. They give a uniformly recurrent two-sided word all of whose factors occur among these words. For completeness, centre longer and longer words and take a diagonal limit on $\mathbb Z$. The space of two-sided words all of whose factors are allowed is nonempty, compact and shift invariant. Take a nonempty minimal closed shift-invariant subset by compactness applied to nested families. Each orbit in it is dense. Translates of any occurring factor cylinder cover this subset and admit a finite subcover, giving bounded gaps. Lemma 8 now gives a minimal prime subage and thus all of $\mathcal C$. The converse in both cases was proved in Lemmas 3 and 8. This proves Theorem C. $\square$

In particular the word case is inexhaustible: any two finite selections can be placed disjointly in the same word. In the template case deleting a moving vertex leaves infinitely many untouched columns, so the kernel (vertices whose individual deletion changes the age) has size at most two. This yields the bounds asked for in [OPZ, Problem 4.19] and a finite table description, not necessarily without repetitions, of the template side.

## 7. Isomorphism versus mutual embedding for tournaments

The countability conclusion in Theorem B cannot be strengthened to countably many **isomorphism** types in general. In fact there are continuum many nonisomorphic countably infinite minimal prime tournaments, all in just one mutual-embeddability type. This concerns [PZ, Question 4(b)]. The starting full two-row tournament is $H[\omega]$ of Boudabbous and Pouzet [BP, Section 5]; we use restrictions of it.

Take two transitive sequences $X=(x_i)$ and $Y=(y_i)$, each oriented from lower to higher indices. All cross edges go from $X$ to $Y$ except $y_i\to x_i$. Keep all of $X$, all even-indexed $y_i$, and an arbitrary subset of the odd-indexed $y_i$.

Each restriction so obtained is prime. A module with a mixed pair $x_i,y_j$ forces all sufficiently late $x_k$, since $x_i\to x_k\to y_j$. Each sufficiently late surviving $y_l$ distinguishes its matched $x_l$ from another late $x_k$, so is forced as well. Every surviving $y_l$ is now forced, since it sees sufficiently late $X$ and sufficiently late $Y$ oppositely. Every matched $X$ is then forced by its comparisons with the $Y$'s, and each unmatched $X$ lies between two matched $X$'s, so is forced as well. A pair of $Y$'s forces an $X$ by the matching. A pair of $X$'s forces a $Y$ if either is matched; otherwise an intervening matched $X$ is forced first.

In any infinite prime restriction there must be infinitely many intact pairs, since otherwise two consecutive selected vertices on one infinite side beyond all intact pairs form a module. Those pairs alone give a copy of the full two-row tournament, proving minimality. Finally $X$ is identified intrinsically as the vertices of finite indegree. Its order type is $\omega$, and the retained $y_i$ are detected by whether $x_i$ has an in-neighbour outside $X$. All the choices therefore give distinct isomorphism types. $\square$

## References

* [OPZ] D. Oudrar, M. Pouzet and I. Zaguia, [Minimal prime ages, words and permutation graphs](https://cdm.ucalgary.ca/article/download/78111/58836), *Contributions to Discrete Mathematics* **21**(1), 149–205. See the signature convention on p. 152, Definition 4.20 and Problem 4.21 on p. 166 and the graph results of Section 5; [2022 preprint](https://arxiv.org/abs/2206.01557).
* [PZ] M. Pouzet and I. Zaguia, [On minimal prime graphs and posets](https://arxiv.org/abs/0812.1276), Section 6.
* [BP] Y. Boudabbous and M. Pouzet, [The morphology of infinite tournaments; application to the growth of their profile](https://arxiv.org/pdf/0801.4069#page=13), definitions of the two-row tournaments and Lemma 16.
* [CKOS] M. Chudnovsky, R. Kim, S. Oum and P. Seymour, [Unavoidable induced subgraphs in large graphs with no homogeneous sets](https://arxiv.org/abs/1504.05322).
* [MT] M. Malliaris and C. Terry, [On unavoidable induced subgraphs in large prime graphs](https://homepages.math.uic.edu/~terry/primegraphs.pdf).
