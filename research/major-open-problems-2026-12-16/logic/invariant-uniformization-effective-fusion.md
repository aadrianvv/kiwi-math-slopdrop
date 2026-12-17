# Simultaneous effective invariant uniformization without smoothness

**Theorem.** There is a nonsmooth lightface $\Delta^1_1$ equivalence relation $E$ on Baire space such that **every** lightface $\Delta^1_1$ $E$-invariant relation $P\subseteq\mathbb N^{\mathbb N}\times\mathbb N^{\mathbb N}$ has a lightface $\Delta^1_1$ $E$-invariant uniformization whenever one of the following holds:

1. All sections have positive measure for a fixed $\Delta^1_1$ Borel probability measure.
2. All sections are nonmeager.
3. All sections are nonempty and $K_\sigma$.

The same $E$ works for all three clauses. This answers [Kechris–Wolman, *Invariant uniformization*, Problem 2.13 and Theorem 2.8](https://arxiv.org/pdf/2405.15111#page=20). They prove the countable-sections version (Theorem 2.10 and Corollary 2.11). We use their analytic-kernel pullback method, replacing generic collapse for countable sets by compact cores and a fusion over the lightface tasks. There is no assertion for arbitrary Borel inputs; their Theorem 1.5 rules that out.

## 1. A base equivalence and its generic compact sections

Take $X=(2^{\mathbb N})^{\mathbb N}$ and $Z=2^{\mathbb N}$. Use fair product probability $\lambda$ on $X$, and let $F$ be eventual rowwise eventual equality:
$$
 xFx'\quad\Longleftrightarrow\quad
 \exists m\ \forall n\ge m\ \exists k\ \forall j\ge k\quad x(n,j)=x'(n,j).
$$
This is $\Delta^1_1$. It contains modifications of finitely many entire rows and the action of
$$
 G=H^{\mathbb N},\qquad H=\bigoplus_{\mathbb N}\mathbb Z/2
$$
by rowwise addition, with $H$ discrete. In particular any $F$-invariant Borel subset of $X$ is meager or comeager, and null or conull, by the zero-one laws for finite bit changes.

Let $R\subseteq X\times Z$ be $F$-invariant, meaning $R_x=R_{x'}$ for $xFx'$, and suppose that $R_x=\bigcup_iK_i(x)$ is nonempty for all $x$, with Borel compact-valued maps $K_i$. Write $U_m$ for the open subgroup of $G$ fixing the first $m$ rows. We establish the following auxiliary assertion:
$$
 \text{For some }i,m,\ \text{for nonmeager many } u\in(2^{\mathbb N})^m,\
 \exists y\in Z\quad \forall^*v\quad y\in K_i(u,v). \tag{1}
$$
Here $v$ gives all remaining rows and $\forall^*$ means for comeager many. In particular such a $y$ satisfies $R(x,y)$ for comeager many $x$, because the initial $m$ rows can be changed arbitrarily.

For each basic coset $W=U_m h$ put
$$
 C_{i,W}(x)=\{y:\forall^*g\in W,\ y\in K_i(gx)\}.
$$
These are Borel compact-valued maps. The membership relation is Borel by the category quantifier; sections are closed by applying a countable intersection of comeager sets along a convergent sequence, hence compact in $Z$. Hitting an open set is a Borel test by projection with $K_\sigma$ sections. Every $y\in R_x$ belongs to some such core: the Borel sets of $g$ with $y\in K_i(gx)$ cover $G$, so one is comeager in a nonempty basic coset. There are countably many cosets.

Consequently some $C_{i,W}$ has nonmeager nonempty-value domain. It is $U_m$-invariant, since the group is abelian and $W U_m=W$. By Kuratowski–Ulam, for nonmeager many fixed prefixes $u$ the domain has nonmeager tail section. For each such prefix the compact-valued map is generically constant with nonempty value on the tail, by the topological zero-one law applied to its countably many cylinder-hit predicates. Choose a point $y$ in that value. Then for comeager many $v$ and comeager many $g\in W$ we have $y\in K_i(g(u,v))$. By Kuratowski–Ulam in the other order some fixed $g$ works for comeager many $v$. Translation of the tail preserves comeagerness, and the translated prefix is $h u$, with $h$ the same for all these prefixes. This proves (1).

## 2. Deterministic subcube step

A cube $Q$ is given by declaring each bit of $X$ free, fixed zero, or fixed one, with infinitely many free bits in **each** row. Its parametrization $q:X\to Q$ fills the free bits in each row in increasing order from the corresponding input row. This is a homeomorphism reducing $F$ to its restriction. Pullback by $q$ therefore preserves the hypotheses on $R$ in all three cases of the theorem.

For each appropriate $R\subseteq X\times Z$, cube $Q$ and integer $e$, we describe a deterministic procedure returning $y\in Z$ and a subcube $Q'\subseteq Q$ with
$$
 Q'\subseteq\{x:R(x,y)\},\qquad
 \text{the first }e\text{ free bits in each of the first }e\text{ rows stay free}. \tag{2}
$$
Apply the following methods in the parameter space, replacing $R$ by its pullback. Protection of the finitely many requested positions is automatic at the end: freeing any previously fixed parameter bits at those finitely many positions preserves the inclusion by finite-change invariance. Then transport back by $q$.

We specify the definability needed in §3. Given well-founded Borel codes of the input predicates, including compact-tree bit predicates in case 3, and real codes for measures and $Q$, the step uses deterministic arithmetic operations on reals and recursion through the given well-founded Borel syntax. In particular an entire computation can be witnessed by a real with arithmetically checkable conditions (with uniquely determined outputs on valid input). At each countable search use the first successful index under fixed enumerations. Here are details.

* **Category.** With nonmeager sections, $R$ is nonmeager in the product by Kuratowski–Ulam. For a coded Borel set one obtains an open set modulo a countable union of closed nowhere dense sets by recursion on the code: for countable unions take unions of the open approximations and collect errors; for complements use the interior of the closed complement of the open approximation and add its boundary to the errors. Work in the clopen cylinder bases, so all these operations on open and closed codes are arithmetic. Choose a nonempty basic rectangle $V\times W$ where $R$ is comeager, with the displayed errors. Choose $y\in W$ so each closed nowhere dense error has nowhere dense horizontal section in $V$: for each error and each basic subcylinder of $V$ the union of open subcylinders of $W$ allowing a smaller error-free subrectangle is dense open. Meet these countably many dense opens by nested cylinders with lengths tending to infinity. Thus $R^y=\{x:R(x,y)\}$ is comeager in $V$, hence comeager in $X$ by the zero-one law. Applying the same open-mod-meager recursion to the section yields a sequence of dense opens with intersection contained in $R^y$.
  
  Such an intersection contains a cube: at each stage, in a fixed enumeration of the matrix positions, retain a new free bit in a designated row (visiting each row infinitely often), fixing any intervening bits, then extend the current finite prefix by a common finite word so all variations of the chosen free bits land in the next dense open. This works by intersecting finitely many dense open sets of continuing tails.
* **Measure.** With positive sections for the given $\nu$ on $Z$, $R$ has positive $(\lambda\times\nu)$-measure. Obtain a positive compact subset $L\subseteq R$. Explicitly, inner closed and outer open approximations with any prescribed rational error are constructed by recursion: interchange them under complements; for countable unions use summably small child errors totaling less than half the requested error, take the union of outer sets and a sufficiently large finite union of inner sets. The first sufficient finite union can be found by the strict error inequality since measures of open sets are limits of measures of finite cylinder unions. Use successively smaller errors until the inner measure is positive.
  
  Take rational $0<\delta<(\lambda\times\nu)(L)$. For a binary word $s$ test
$$
 \lambda(\operatorname{proj}_X(L\cap(X\times[s])))\ge\delta .
$$
  This is arithmetic on compact codes (use the decreasing finite-level approximations). The good words form a finitely branching tree with a branch by Fubini. Choose the leftmost branch by testing for arbitrarily long extensions. Its $y$ satisfies $\lambda(L^y)\ge\delta$ by compactness.
  
  Starting from $A=L^y$, a positive compact set, recursively choose fresh coordinates $p$ in prescribed rows, visiting each row infinitely often, so $A\cap(A+e_p)$ still has positive measure, and replace $A$ by this intersection. Such coordinates exist arbitrarily far out in each row by continuity of translations in measure (approximate $A$ by a finite union of cylinders). The compact sets decrease to a nonempty intersection; choose its leftmost point. Every finite flip of its selected bits belongs to $L^y$ by the iterative intersections; the same holds for all flips by closedness. This is the required cube.
* **Compact unions.** Use (1). Given $i,m,u$, mark a binary string $s$ good when
$$
 \forall^*v\quad K_i(u,v)\cap[s]\ne\varnothing.
$$
  A common point for comeager many $v$ exists iff this tree has strings of every length. Indeed take a branch and intersect the countably many comeager sets, using closedness. These are Borel tests on $u$ uniformly constructed from the input codes: for a Borel set $B(u,v)$ the predicates that the section is comeager or nonmeager in any given basic cylinder are obtained by recursion on the syntax. For nonmeagerness, countable unions use disjunction, and a complement is nonmeager on a cylinder iff the original set is meager on some subcylinder, by the Baire property. Comeagerness uses nonmeagerness on every subcylinder. This constructs codes by well-founded operations.
  
  Find the first $i,m$ for which the set of good prefixes $u$ (the tree is infinite) is nonmeager. This is an arithmetic test after the open-mod-meager recursion. Choose a point of that set by nested cylinders, then take the leftmost branch $y$ of its tree. By (1) and finite-row invariance $R^y$ is comeager. Finish as in the category case.

## 3. Analytic fusion through the lightface tasks

Use a $\Pi^1_1$ set $I\subseteq\mathbb N$ of valid task codes. Each $e\in I$ specifies a lightface $\Delta^1_1$ $F$-invariant $R_e\subseteq X\times Z$ and one of the three hypotheses, with a $\Delta^1_1$ probability supplied in the measure case and an effective compact cover in the compact-union case. To detail coding:

* Use natural-number indices of recursive well-founded Borel codes. Verification of well-founded syntax is $\Pi^1_1$; evaluation on promised inputs is witnessed by a real recording the truth table on all nodes. Thus violations of invariance are analytic, and so are violations of nonmeagerness or positive measure at some section by the deterministic computations above. Measure inputs can use $\Delta^1_1$ bit codes for the cylinder probabilities with the usual arithmetic validity checks.
* In the compact case supply a single $\Delta^1_1$ predicate on $(i,x,s)$ for the bits of the (possibly empty) pruned binary trees coding the compact sets. Require tree validity, a nonempty tree for some $i$ at every $x$, and equality of their union with $R_e$; these have analytic failure witnesses on valid syntax. By [Kechris–Wolman, Theorem 2.2(4)](https://arxiv.org/pdf/2405.15111#page=11) every $\Delta^1_1$ relation with nonempty $K_\sigma$ sections admits such data. Even if supplied only with individually $\Delta^1_1$ compact maps, take the $\Pi^1_1$ set of codes for total individual compact maps contained in the relation; choose for every pair in the relation a code covering it by $\Pi^1_1$ uniformization into the naturals. This choice is $\Delta^1_1$ on that $\Delta^1_1$ domain. Its analytic range is contained by effective separation in a $\Delta^1_1$ subset of the valid codes. Uniformly evaluate those, padding with empty compact sets.

We order $I$ in a way allowing an analytic computation of the whole history up to any **valid** task. Choose uniformly recursive trees $T_e$ with $e\in I$ iff $T_e$ is well-founded. Order valid tasks by the order type of the Kleene–Brouwer order on $T_e$, breaking ties by the ordinary natural-number order. This is a well-order of the countable set $I$; write it $\prec$.

At task $e$, intersect all preceding cubes (start with $X$), and perform §2 with this input cube and the integer $e$ itself as protection parameter. Call the outputs $Q_e,y_e$. At **every** limit, including after all tasks, the intersection is a cube: it is coordinatewise nested, and for fixed row $n$ and number $j$ of desired free bits, only the finitely many codes $e\le\max(n,j)$ could change the first $j$ free bits of that row. Beyond those steps in any given initial segment the positions survive every further intersection in it. Formally, use transfinite induction on initial segments, taking the last of those finitely many steps in the segment if any. This numerical protection is essential; the rank order itself need not have an effective cofinal sequence.

Here is the analytic bookkeeping. On a valid input $e$ an existential real can give the entire predecessor set and its order, including $e$. For each $d$, certify that it fails validity by an infinite branch through $T_d$, or compare its Kleene–Brouwer order with that for $e$. Positive predecessor claims require an isomorphism onto an initial segment (strict or equal with the correct tie test). For a nonpredecessor, use a branch or the reverse initial-segment comparison. These tests are arithmetic on the proposed maps and countable orders. An ill-founded order cannot embed into a well-order; allowing it in a *reverse* certificate cannot falsely declare a predecessor invalid. Record similarly the comparisons between the listed predecessors, now all valid. All certificates exist and give precisely the true initial segment for valid $e$.

On this countable ordered segment require the same real to record each cube, label, and the computations of §2 on the intersection of earlier cubes. The intersection code is arithmetic from the earlier fixed-bit data. Every recursion on Borel syntax is checked by its local equations; any derived Borel codes used in §2 are well-founded by construction on valid inputs. Such a history exists and all histories agree on the outputs by well-founded induction. Hence there are uniformly $\Sigma^1_1$ output predicates on promised inputs; no universal recursion oracle through all countable ordinals is being used. In particular for each valid $e$, $y_e$ is $\Delta^1_1$, by testing each possible bit with the existential history.

Consequently
$$
 C_0=\bigcap_{e\in I} Q_e
$$
is lightface analytic: for each natural $e$ witness either its invalidity by a branch or a history with the input point in $Q_e$. Countably many real witnesses combine into one. This is a cube by the protection argument. Let $C=[C_0]_F$ be its $F$-saturation, again lightface analytic. For **each** valid task there is a fixed $\Delta^1_1$ point $y_e$ with
$$
 C\times\{y_e\}\subseteq R_e, \tag{3}
$$
since $R_e$ is invariant.

## 4. Pullback and completion

Represent $C$ as the image of a recursive closed $N\subseteq\mathbb N^{\mathbb N}$ under a $\Delta^1_1$ projection $c:N\to X$. Define $aEb$ by equality or by $a,b\in N$ and $c(a)F c(b)$. This is $\Delta^1_1$ and nonsmooth. Indeed $C_0$ contains a continuous copy of $E_0$ reducing it to $F$: fill every free bit of row $n$ by the same input bit $z(n)$. If a Borel reduction of $E$ to equality existed, its values over the preimages in $N$ of this copy would induce a function on $2^{\mathbb N}$ with analytic graph and full domain, thus Borel. It would reduce $E_0$ to equality, impossible.

Let $P$ be any relation in the theorem. Embed the target as the dense $G_\delta$ of binary sequences with infinitely many ones by $a\mapsto 0^{a_0}1\,0^{a_1}1\cdots$. This preserves nonmeagerness and compact unions, and carries a $\Delta^1_1$ probability to a $\Delta^1_1$ probability by summing cylinder values. Write $\widetilde P$ for the embedded relation.

Over $C\times Z$, the pairs $(x,y)$ with $\widetilde P(a,y)$ for a lift $a\in N$ of $x$ and those with its negation are disjoint analytic sets, invariant for $F$ in $x$. Separate them by a $\Delta^1_1$ invariant relation $R$ on $X\times Z$. We use effective invariant separation as in [Kechris–Wolman, proof of Theorem 2.10](https://arxiv.org/pdf/2405.15111#page=20): equivalently apply second reflection to a set closed under the equivalence relation and forbidden to meet the other analytic set, as at the end of [Thornton, Lemma 3.4](https://arxiv.org/pdf/2105.04063#page=8).

The set of $x$ for which $R_x$ satisfies the required hypothesis contains $C$, is $F$-invariant and is $\Pi^1_1$. For the measure and category properties this follows from Borel-code calculations. In the compact case use effective Hurewicz for the $K_\sigma$ condition, and the effective $K_\sigma$ uniformization theorem for nonemptiness (equivalently, on $K_\sigma$ sections it suffices to have a point $\Delta^1_1(x)$). See [Kechris–Wolman, §§2 and 4.5](https://arxiv.org/pdf/2405.15111#page=42). By invariant separation take an invariant $\Delta^1_1$ intermediate set containing $C$ on which the hypothesis holds. Off that set replace each section by $Z$. This gives one of the valid tasks of §3, and it still agrees with $\widetilde P$ over $C$.

By (3) a single $\Delta^1_1$ output, decoded back into Baire space, works on $N$. Off $N$ the relation $E$ is equality, so apply ordinary effective uniformization for the respective hypothesis [Kechris–Wolman, §2.4](https://arxiv.org/pdf/2405.15111#page=16) to $P$ there. Combining gives the required $\Delta^1_1$ invariant uniformization. $\square$
