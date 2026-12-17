# A four-element bounded-width CSP with $\boldsymbol\Sigma^1_2$-complete Borel solvability

**Theorem.** A fixed finite relational structure on four points, of maximum arity three, has bounded width, yet its Borel CSP is $\boldsymbol\Sigma^1_2$-complete. Hardness already holds for closed constraint relations with at most three constraint incidences per variable and Gaifman degree at most three. There is also a lightface $\Delta^1_1$ instance, with the same restrictions, having a Borel solution and no lightface $\Delta^1_1$ solution.

This gives a negative answer to [Thornton, *An algebraic approach to Borel CSPs*, Problem 1.14](https://arxiv.org/pdf/2203.16712#page=5) and disproves the bounded-width equivalences in [Grebík–Vidnyánszky, *Complexity of Linear Equations and Infinite Gadgets*, Conjecture 5.1](https://arxiv.org/pdf/2501.06114#page=11). It does not refute the separate possibility of a $\boldsymbol\Pi^1_1/\boldsymbol\Sigma^1_2$-complete dichotomy.

## 1. Template

Let $D=\{\bot\}\sqcup\mathbb Z/3$ and $b(u)=1_{u\ne\bot}$. Write $\rho$ for cyclic increment on the three active values, fixing $\bot$. Take the following relations:

* All unary subsets (we use only the inactive and active lists).
* Equality and equal status $b(u)=b(v)$.
* Status implication $b(u)\le b(v)$, and status OR $b(w)=b(u)\vee b(v)$.
* The guarded equation
$$
 G(s,y,z):\quad s=\bot\ \Longrightarrow\ z=\rho(y).
$$

The commutative winner operation $*$ is rock–paper–scissors on the three active values ($i+1$ beats $i$), with $\bot$ losing to them all and $u*u=u$. It preserves all relations. Indeed $b(u*v)=b(u)\vee b(v)$, and an output guard is inactive only when **both** input guards are inactive, in which case $\rho$ commutes with $*$. Unaries are preserved by conservativity.

Thus the structure has bounded width by the usual bounded-width theorem (Barto–Kozik, with the weak near-unanimity characterization): any binary-tree fold of $*$ using each variable once is idempotent and weak near-unanimous in every arity $\ge3$. On a pair it is simply maximum, so its value with one exceptional $y$ among $x$'s is always $x*y$, also the same in arities three and four. Equivalently, in [Thornton, Theorem 2.13](https://arxiv.org/pdf/2203.16712#page=13), no nontrivial affine module can realize the inherited identities $x*y=y*x$, $x*x=x$, $x*(x*y)=x*y$: an affine operation would be $Lx+Ly$ with $2L=I$ and $L^2=L$, impossible. All singleton predicates are present, so the template is idempotent in the CSP sense.

This tournament-preserved example is minimal within its class; §7 gives an absolute minimum-sized three-element example with a different algebra. The tournament is not upper-chain: the winner upper cone at $\bot$ contains the entire active three-cycle.

## 2. The countable disjunction device

Put $K=(\mathbb Z/3)^{\mathbb N}$ with product Haar probability $\mu$, and let $e_n$ be the vector $1$ at $n$ and zero elsewhere, with indices starting at zero. There is no measurable $F:K\to\mathbb Z/3$ satisfying
$$
 F(x+e_n)=F(x)+1\quad\text{a.e. for every }n.
$$
Indeed approximate $F$ within error probability $<1/3$ by a function depending on a finite prefix (density of the cylinder algebra). For $n$ beyond that prefix the approximant is unchanged by the translation and is correct at both points on a positive measure set. In contrast any prefix $0\le n<k$ of equations is solved by $F(x)=\sum_{n<k}x_n$.

An invariant Borel status $K\to\{0,1\}$ under each translation $x\mapsto x+e_n$ is constant a.e. This follows by the tail zero-one law: invariance under the finitely supported translations makes the level sets tail events. Equivalently such a set is independent of every finite prefix by finite translation invariance.

## 3. Reduction from full Borel uniformization

The set of trees $T$ on $\mathbb N\times\mathbb N$ for which $[T]$ admits a **full Borel uniformization** is $\boldsymbol\Sigma^1_2$-complete, by Adams–Kechris, in exactly this form in [Todorčević–Vidnyánszky, Corollary 3.2](https://arxiv.org/pdf/1710.05079#page=10). The use of a tree-section gadget is also consistent with the general reduction framework of [Bernshteyn–Kátay, Theorem 3.1](https://arxiv.org/abs/2612.21221); below we use the Adams–Kechris result directly. This asks for a Borel $h:\mathbb N^{\mathbb N}\to\mathbb N^{\mathbb N}$ with $(\alpha,h(\alpha))\in[T]$ for **every** $\alpha$.

For each $\alpha\in\mathbb N^{\mathbb N}$ put $T_\alpha=\{t:(\alpha\upharpoonright |t|,t)\in T\}$. Use separate variables at every $\alpha$; suppress this index below. For every $t\in\mathbb N^{<\mathbb N}$, $n\in\mathbb N$ and $x\in K$, use variables
$$
 A_t(x),\qquad S_{t,n}(x),\qquad Y_t(x).
$$
Here $A_t$ records node status and $S_{t,n}$ the prefix OR of child statuses. Impose for every relevant index:

1. $A_\varnothing(x)$ is active; $A_t(x)=\bot$ for $t\notin T_\alpha$.
2. $A_t(x)$ and $A_t(x+e_n)$ have equal status.
3. $S_{t,0}(x)$ has the status of $A_{t^\frown 0}(x)$. For $n>0$ the status of $S_{t,n}(x)$ is the OR of the statuses of $S_{t,n-1}(x)$ and $A_{t^\frown n}(x)$.
4. $b(A_t(x))\le b(Y_t(x))$ and
$$
 G\big(S_{t,n}(x),Y_t(x),Y_t(x+e_n)\big).
$$

Suppose there is a Borel solution. For each $\alpha$ and $t$ the status of $A_t$ is a.e. constant by step 2. Its essential value $a_t(\alpha)$ is Borel in $\alpha$, by integration of a Borel indicator against a fixed probability. At each fixed $\alpha$ we have only countably many status functions, so all these equalities hold simultaneously off a single null set. The root is active and only tree nodes can be active. If $a_t(\alpha)=1$ but every child has essential value zero, every prefix guard is inactive a.e., and $Y_t$ is active a.e. Thus after arbitrarily replacing any exceptional inactive values it gives the impossible measurable function of §2 (translations preserve null sets). Every essentially active node has an essentially active child. Following the least such child from the root gives the desired Borel uniformization: every finite prefix is produced by recursion on Borel tests and minimization over the naturals.

Conversely, from a full Borel uniformization $h$, make exactly the prefixes of $h(\alpha)$ active, with $A_t$ and $S_{t,n}$ independent of $x$ and using $0\in\mathbb Z/3$ as the default active value. For inactive nodes put $Y_t\equiv\bot$; this satisfies all of their translation equations since $\rho(\bot)=\bot$. For an active node of length $j$ the branch continues by child $k=h(\alpha)(j)$, so exactly the equations $n<k$ are imposed. Take $Y_t(x)=\sum_{n<k} x_n$ modulo three, including the empty sum when $k=0$. These choices are Borel and satisfy all constraints.

## 4. Codes and bounded incidence

The space of variables is a countable discrete sum of copies of $\mathbb N^{\mathbb N}\times K$, with the discrete tags recording kind and finite indices. This is effectively homeomorphic to Baire space by coding the tag as first symbol and interleaving by coordinate pairs $(\alpha_i,x_i)\mapsto3\alpha_i+x_i$. For fixed discrete scheme indices each relation is closed: on clopen tag tuples it is a finite union of graphs given by equality of the $\alpha$'s and specified coordinate translations in $K$, with the omitted-node test clopen. In the equal-status case the adjacent tag repetitions in step 2 allow all $n$, so to make the closedness assertion literal and to give bounded incidence we apply the following port construction **before forming the final relations**.

Enumerate the displayed schemes with all their discrete indices fixed (including $n$ for every translation), but leaving $\alpha,x$ variable. Each scheme has at most three slots; every one slot determines $\alpha,x$ uniquely, since its shift of $x$ is fixed and invertible. Give every original variable an equality spine indexed by $\mathbb N$, with successive spine copies constrained equal, and attach one leaf copy by equality at each spine position. Use a distinct leaf port for each (scheme, slot) pair, using the same port for that slot throughout its continuous parameter family. Unused ports do no harm. A spine copy has at most three equality neighbors. A leaf has one equality neighbor and at most two neighbors from its unique scheme constraint. Each copy belongs to at most three constraints. Solutions lift by repetition and descend by reading the first spine copy, Borelly and effectively.

Now in the clopen tuple of tags **including ports**, each final relation is closed by the preceding graph description, with at most one fixed scheme to check, or the spine or leaf equality. Its code varies continuously with $T$: on basic cylinders all coordinate tests are fixed countable intersections of clopen tests except membership of $(\alpha\upharpoonright |t|,t)$ in $T$, expressible by splitting into the countably many fixed prefixes and inserting a single tree bit in each piece. Equivalently, enumerate forbidden finite-prefix cylinders by checking discrete tags, failed equalities of initial coordinates, and failed tree predicates once the input prefix is long enough. Each decision uses finitely many bits of $T$, giving continuous negative closed codes or the corresponding fixed-shape Borel codes. In particular these also form a Borel family in the section formulation of CSP complexity. The general upper bound is $\boldsymbol\Sigma^1_2$ by quantifying a Borel solution code and checking the universal constraints. This proves completeness even for the restricted instances.

## 5. Direct lightface counterexample

Take a recursive tree $U\subseteq\mathbb N^{<\mathbb N}$ with a branch but no hyperarithmetic branch (Kleene tree), and use $T$ given by $(s,t)\in T$ iff $|s|=|t|$ and $t\in U$. Thus $T_\alpha=U$ for all $\alpha$. A constant branch gives a Borel solution and the port construction is effective. If there were a $\Delta^1_1$ solution, restrict to recursive $\alpha=0^\infty$. The essential node statuses form a $\Delta^1_1$ set of $t$'s: for any uniformly lightface analytic family $E_t\subseteq K$ the test $\mu(E_t)>1/2$ is lightface analytic. Here is a direct proof. Write $E_t$ as the projection of a uniformly recursive closed set $C_t\subseteq K\times\mathbb N^\mathbb N$. Then
$$
 \mu(E_t)>1/2\ \Longleftrightarrow\
 \exists h\in\mathbb N^\mathbb N:\quad
 \mu\big(\operatorname{proj}_K[C_t\cap\{(x,y):\forall j\ y(j)\le h(j)\}]\big)>1/2.
$$
Indeed, successively bound one witness coordinate at a time, losing at most a prescribed summable sequence of errors smaller in total than the excess over $1/2$. This uses continuity from below for the analytic, hence measurable, projections. The resulting projections decrease, and their intersection equals the right-hand projection for that $h$: take a subsequence of witnesses converging on progressively longer prefixes, using the eventual coordinatewise bounds and closedness. Conversely the bounded projection is a subset of $E_t$. Given $h$, the bounded projection is compact; its measure is the decreasing limit of the rational measures of the finite-level projected tree cylinders, computable relative to $h$, by finite branching. The strict comparison is therefore arithmetical relative to $h$, proving the test analytic.

Apply the test to both the active sets and their complements. Since the measures are zero or one, the essential statuses are uniformly $\Delta^1_1$. The least-active-child recursion gives a hyperarithmetic branch of $U$, impossible.

## 6. Exact boundary for tournament operations

For a fixed finite tournament, the following are equivalent:

1. Every winner upper cone $U_a=\{b:a*b=b\}$ is transitive.
2. **Every** finite relational template on the tournament domain preserved by this winner is Borel-effectivizable.
3. **Every** such template has a coanalytic Borel CSP.

The forward implication is the [companion upper-chain tournament theorem](borel-upper-chain-tournaments.md); effectivization gives the coanalytic bound as in Thornton. For the converse, a nontransitive upper cone contains a directed triangle (a tournament without a directed triangle is transitive). The cone's base $a$, which loses to all other members, cannot be on that triangle. It supplies the fourth value $\bot$ of §1. Interpret the hard relations exactly on these four elements as subsets of the ambient powers; they remain invariant under the ambient winner. In the port construction every vertex lies in a copy-ray equality relation, here interpreted as equality restricted to those four values. Equivalently one can take genuine ambient equality and prescribe the four-element unary list at a reserved port on each ray. Hence the same reduction, with the same incidence bound, applies. This is a dichotomy for the **all-invariant-templates property of an operation**, not a classification of each individual template compatible with a non-upper-chain tournament.

## 7. A minimum-sized example

The tournament condition is an additional strength of §1. Without it, the smallest domain for a bounded-width counterexample has **three** elements.

Use $D=\{\bot\}\sqcup\mathbb Z/2$ with the exact same relations as in §1 (now $\rho$ swaps the active bits). For $m\ge3$ define $W_m$ by ignoring inactive inputs and taking majority of the remaining bits, breaking ties by the first active bit; if there are no active inputs return $\bot$. This is conservative, its status is OR of all input statuses, and it commutes with the swap. Thus it preserves all relations, including the guarded equation, since an inactive output guard means every input guard is inactive. It is idempotent weak near-unanimous: with one exceptional $y$ among $x$'s it returns $x$ if $x$ is active, otherwise $y$, independent of the position and arity. This gives bounded width by the same characterization. Use $K=(\mathbb Z/2)^{\mathbb N}$ and addition modulo two throughout §§2–5 (coding paired symbols by $2\alpha_i+x_i$); every argument goes through unchanged.

For minimality, Boolean bounded-width CSPs are effectivizable; compare [Thornton, Corollary 1.16](https://arxiv.org/pdf/2203.16712#page=5). Here are details without a complexity assumption. A non-core Boolean template has a constant endomorphism, so a constant solution works whenever any solution exists. Otherwise take idempotent weak near-unanimity operations of arities three and four with the same one-exception value. A nonprojection binary minor gives min or max, hence width one. If all binary minors are projections, the ternary operation is majority or minority. In the minority case the four-ary operation $W$ returns the exceptional entry on every three-against-one input. Choose a repeated pair of positions so that $T(x,y,z)$, obtained by putting $x$ there and $y,z$ in the other two positions, has $T(y,x,x)=x$: this is possible since the binary minor $W(u,u,v,v)$ projects onto one pair, so duplicate the opposite pair. Also $T(x,x,y)=T(x,y,x)=y$. Applying minority to $T(x,y,z),T(y,z,x),T(z,x,y)$ now yields majority. Boolean majority is the dual discriminator, so Thornton's Theorem 1.13 applies. The one-element case is immediate.

The three-element template has no conservative commutative binary polymorphism: the guard pinned at $\bot$ would force it to commute with the active flip, and its value on the active pair would be an active fixed point. The four-element example is separately minimal among tournament winners that permit a hard invariant template, since all tournaments on at most three points are upper-chain.

For both domain sizes, the closed instances above have hyperfinite connectedness. Vertices can only connect with the same $\alpha$ and eventually equal $x$-coordinates, with countably many discrete tags. Finite equivalence relations bounding the tags by $m$ (leaving larger tags singleton) and requiring agreement after the first $m$ coordinates exhaust this ambient relation; intersect them with the Borel connectedness relation of the locally finite graph.
