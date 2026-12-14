# When is a uniform-hypergraph reduct finitely homogeneous?

Research draft. Companion to [the gauge description](PROOF.md) and [the unique subgroup parameters](CLASSIFICATION.md).

## 1. Exact test and a contrast

Consider a first-order reduct of the generic finite-colour unordered $r$-uniform hypergraph. Use the actual reduced palette $D$ and star subgroups $D_0,\ldots,D_{r-1}$ from Theorem B; $D_r=1$. On a finite set $I$ let $P_I$ denote the group of allowed gauges, acting on $D$-diagrams by colour permutations on each edge. These are the projections of the corresponding closed permutation-invariant gauge group $P$ on a countably infinite index set. The equivalence of injective tuples is exactly the orbit equivalence of the projected diagrams under $P_I$.

Say that the reduct is **finitely homogeneous** if it is interdefinable with a homogeneous structure in a finite relational language. This is not simply the existence of a finite relational presentation without the homogeneity requirement.

**Theorem.** The following are equivalent:

1. The reduct is finitely homogeneous.
2. There is a fixed $m$ such that on every finite $I$, two $D$-diagrams are in the same $P_I$-orbit whenever their restrictions to each set of at most $m$ indices are in the same orbit there.
3. Each $D_i$ with $1\le i<r$ acts semiregularly on $D$: no nonidentity member fixes a colour.

There is no semiregularity requirement on the global group $D_0$. If (3) fails, for every $m$ one can take a counterexample to (2) in which the two diagrams differ on just one edge.

**Random version.** For *every* such reduct there is a constant $m'$ with the following property. If the input diagram on $n$ indices has independent colours, with each reduced colour having probability at least a fixed $\eta>0$ on each edge, then with probability $1-\exp(-\Omega(n))$ the local test of (2) with bound $m'$ is correct for this input against **every** target. Here $m'$ can depend on $\eta$.

For two colours semiregularity is automatic; finite-language homogeneity in this case is part of [Thomas's 1996 result](https://doi.org/10.1016/0168-0072(95)00061-5). For graphs the random version is related to the question after §6 of [Cameron–Tarzi](https://www.sciencedirect.com/science/article/pii/S0195669803000970); see also [the explicit cohomological tests](COHOMOLOGY.md). The distinction in the theorem is between a **worst-case** bound on arity and a bound working on random inputs.

To see (1) implies (2), take $m$ at least the maximum arity of the homogeneous presentation. Agreement of small tuple orbits implies agreement of atomic diagrams there, and then homogeneity gives the common orbit. All projected finite diagrams can be lifted and realized in the generic structure. Conversely for (2) one may name the finitely many tuple orbits up to size $m$ (including equality patterns); their partial isomorphisms then extend, and these relations and the original reduct have the same closed group and hence the same first-order definitions. It remains to prove the orbit tests.

## 2. Finite tests for the literal gauges

We first forget the action on diagrams. This is important: a gauge may not be determined by its effect on an individual diagram.

**Lemma 1.** Let $L$ be any finite group and $P\le L^{[\Omega]^r}$ a closed subgroup invariant under all permutations of the countably infinite index set $\Omega$. Membership in the projection $P_I$ on a finite $I$ is tested by restrictions of bounded size, uniformly in $I$.

**Proof.** For $A\subseteq\Omega$ of size $a\le r$ let $P^A$ be the subgroup of elements of $P$ equal to the identity off the star of $A$. Write $P^A_I$ for its projection to $I\supseteq A$. We prove bounds $m_a$ for these tests, using test sets containing $A$, by descending induction. We may always take $m_a\ge 2r$. In particular the tests enforce support on the star by inspecting $A$ together with any edge. For $a=r$ the label on $A$ determines a star-supported gauge, so this is enough.

Suppose all larger core sizes have bounds. There is an integer $b$ such that for $A\subsetneq C\subseteq I$, $|C|\le r$, $|I|\ge b$,
$$
 p\in P^A_I,\qquad p(e)=1\text{ when }C\not\subseteq e
 \quad\Longrightarrow\quad p\in P^C_I.                              \tag{1}
$$
Otherwise use counterexamples with $|I|$ tending to infinity. By induction, nonmembership is witnessed on some $W\supseteq C$ of bounded size. Pass to a subsequence and relabel so $A,C,W$ and the forbidden restriction on $W$ are fixed, and the finite sets $I$ exhaust $\Omega$ increasingly. Lift the gauges to $P^A$ and take a pointwise convergent subsequence by compactness. Its limit is supported on the star of $C$, contradicting the forbidden restriction.

Take $m_a=a+b+2r$. Suppose the tests pass. We can assume $|I|>m_a$. Choose $b$ anchor indices $R$ outside $A$ in $I$. Multiply by the inverse of an element of $P^A$ matching the given gauge on $A\cup R$. The tests still hold. Now process nonempty $X\subseteq I\setminus(A\cup R)$ of size at most $r-a$ by increasing size. On $A\cup R\cup X$ the residual gauge is in $P^A_{A\cup R\cup X}$ by a local test, and it is trivial on every edge missing a member of $X$ by the earlier steps. By (1) it has an extension in $P^{A\cup X}$. Multiplying by the inverse of this extension normalizes the patch without changing any earlier patch. At the end all edges containing $A$ are normalized, and the rest were trivial. This proves the induction. Take $A=\varnothing$. $\square$

## 3. Semiregularity and gluing

Assume (3) of the theorem. There is a number $b$ such that for any $D$-diagram $Z$ on finite $I$ and any $p\in P_I$ stabilizing it,
$$
 p|_R=1\text{ for some }R\subseteq I,\ |R|\ge b
 \quad\Longrightarrow\quad p=1.                                    \tag{2}
$$
Suppose otherwise and choose a nonidentity edge $e$ in each counterexample. Discard its vertices from the anchors. Restrict to $e$ and arbitrarily many anchors, relabel, and use compactness as above. We obtain a global $p\in P$ with $p(e)\ne1$, identity on edges disjoint from $e$, and with every edge label fixing *some* colour. The latter is a closed coordinate condition since the palette is finite.

Thin infinitely many anchors by Ramsey so the edge label depends only on its intersection with $e$. Restrict and relabel; this preserves membership in $P$ since each finite restriction is realized by a permutation. Let $T\subseteq e$ be inclusion-minimal with a nontrivial label $g$ on intersection $T$. Then $T\ne\varnothing$. Moving $e\setminus T$ to infinity while fixing $T$ yields the pure star on $T$ with label $g$, so $g\in D_{|T|}$ by Theorem B. This contradicts (3) or $D_r=1$, proving (2).

Let $m_0\ge r$ be the bound in Lemma 1 and $h=|\operatorname{Sym}(D)|^{\binom br}$. Take $m=b+h m_0$. Suppose diagrams $Z,Z'$ are locally equivalent to this bound. For $|I|\ge b$ fix anchors $R$ of size $b$. Some one gauge trace on $R$ can be extended, for **each** $U\subseteq I$ of size at most $m_0$, to a matching gauge $p_U$ on $R\cup U$ sending $Z$ to $Z'$ there. Otherwise choose one obstructing $U$ for each of the at most $h$ traces. Their union with $R$ has size at most $m$ and admits no matching gauge.

The chosen $p_U$ agree on overlaps: on the intersection, the quotient of two matching gauges stabilizes the input and is trivial on $R$, so use (2). They give a single gauge on $I$ with all small restrictions permitted. Lemma 1 gives its membership in $P_I$, proving (2) of the theorem.

## 4. A long-cycle obstruction

Suppose semiregularity fails. Choose a colour $\alpha$ and the largest positive $j$ for which $L_j=\operatorname{Stab}_{D_j}(\alpha)$ is nontrivial. Put $L_i=\operatorname{Stab}_{D_i}(\alpha)$ for every $0\le i\le r$. Choose $h\in L_j$ moving a colour $\beta$.

Take a simple even cycle of length $k>\max(m,3)$, with its two bipartition classes distinguished. Adjoin $j-1$ disjoint pairs of new vertices and a fixed set of $r-j-1$ further vertices. For each cycle edge $uv$ and each $\epsilon\in\{0,1\}^{j-1}$, mark the $r$-set
$$
 E(uv,\epsilon)=\{u,v\}\ \cup\
 \{\text{the point }\epsilon_i\text{ in the }i\text{th pair}:1\le i<j\}
 \ \cup\ \{\text{all fixed further vertices}\}.
$$
Add infinitely many unused vertices. In the input, all marked edges have colour $\beta$ and all others colour $\alpha$. In the target change just one marked edge to $h\beta$, at a fixed cycle edge $u_0v_0$ and the all-ones choice.

Every restriction on at most $m$ vertices admits a matching gauge. The retained cycle vertices induce a forest. Assign integers $\lambda_v$ along its components so that $\lambda_u+\lambda_v$ equals one on the distinguished cycle edge if retained and zero on all other retained cycle edges, by recursion from any root. Apply a star labelled $h^{\lambda_v}$ on the $j$-core consisting of $v$ and all the 1-points, when that core is present. These shifts fix $\alpha$, leave every other binary choice on marked edges alone and perform exactly the desired changes at the all-ones choice.

We prove there is no global matching gauge. This implies a finite counterexample by compactness, as any finite matching gauge extends to some member of $P$ and all finite matching conditions are closed.

Suppose a matching gauge exists. Let $H$ be the finite set of cycle, pair, and fixed vertices. Thin the unused vertices by infinite Ramsey so the gauge labels depend only on intersection with $H$. By star extraction ([gauge description, Lemma 3](PROOF.md)), the resulting gauge is a product of stars on subsets of $H$ with labels in the corresponding $D_i$, for $i<r$. Every such factor in the increasing-size extraction has label in $L_i$: for an intersection $T$ of size below $r$ there is an edge meeting an unused vertex with intersection $T$, so its label fixes $\alpha$. Previously extracted factors fix $\alpha$ by induction. There is no $r$-factor.

For clarity we verify the noncommutative cancellation required here. Put $B_i=\langle L_s:s\ge i\rangle$, and $B_i=1$ for $i>j$. Theorem B's commutator condition gives
$$
 [B_i,B_l]\le B_{i+l},\qquad B_i\trianglelefteq B_0.
$$
Indeed commutators of individual generators fix $\alpha$ and belong to $D_{\max(s,t)}$ and $D_{\min(s+t,r)}$ for generator indices $s,t$. This first gives normality, then the asserted bound by passing to the quotient. In particular $B_j=L_j$ is abelian.

Regard the gauge value on $E(uv,\epsilon)$ as a function of the two endpoint variables (first class $u$, second class $v$) and the $j-1$ bits. The same expression is defined on all pairs of the two classes. It is a word in factors with values in $B_i$ depending on at most $i$ variables: membership of a fixed core of size $i$ tests at most $i$ choices.

For a bit coordinate write $\Delta f=f(1)f(0)^{-1}$, eliminating that bit. After $a$ successive differences the function is a product of factors in $B_i$ depending on at most $i-a$ remaining variables, omitting indices $i<a$. To verify the induction, a single factor not depending on the eliminated bit contributes identity; otherwise it loses at least one variable. For products use
$$
 \Delta(fg)=f(1)\Delta(g)f(1)^{-1}\Delta(f).
$$
Conjugating a new factor in $B_l$ of dependency size at most $l-a-1$ by an old factor in $B_i$ of size at most $i-a$ merely introduces a commutator in $B_{i+l}$ of size at most $i+l-a-1$. Conjugation by a product is handled one factor at a time, proving the assertion.

After $j-1$ differences only constant factors and $B_j$-valued factors depending on at most one endpoint remain. Move constants to the right by normality. The result is $a_u b_v c$, with $a_u,b_v\in B_j$ commuting and $c$ constant. On the cyclically consecutive edges of the even cycle take the ordered product of these values with alternating exponents $+1,-1$. It is the identity: $c$ cancels in adjacent pairs and each endpoint occurs once with each sign.

But for every nondistinguished edge the result of taking differences fixes $\beta$. For the distinguished edge the result does not fix $\beta$: at each difference the only exceptional input lies on the 1-side for the bit being eliminated, and multiplication on the right by an inverse fixing $\beta$ preserves this exception. An ordered product of elements of a subgroup and a single element outside it (or its inverse) cannot be the identity. This contradiction includes $j=1$, where no differences are taken. The failure of (2) for every $m$ follows. $\square$

## 5. Random inputs

Let $m_0\ge r$ be as in Lemma 1. By [the distance bound and stabilizer estimate, Lemma 2](CLASSIFICATION.md), some fixed size $s\ge r$ has the following property. Conditional on the colour of any specified edge, an independent random diagram on $s$ vertices with the given lower bound on probabilities has probability at least $1/2$ of having trivial gauge stabilizer. This includes the one-colour case trivially.

With probability $1-\exp(-\Omega(n))$ every edge $e$ has a superset $R_e$ of size $s$ whose induced input has trivial gauge stabilizer. Indeed, for $s>r$ try disjoint groups of $s-r$ extra vertices for that edge. The trials only share its prescribed colour, so conditioning gives independent trials, and the union bound over edges suffices. If $s=r$ there is nothing to try, since each possible input edge already has trivial stabilizer.

On this event suppose a target passes local tests up to $m'=s\binom{m_0}{r}$. On each $R_e$ there is a unique matching gauge, prescribing a value at $e$. For any set $U$ of at most $m_0$ indices, the union of the $R_e$ for $e\subseteq U$ has size at most $m'$ and admits a matching gauge. By uniqueness its restriction to $U$ is exactly the collection of prescribed values. Thus the assembled gauge belongs to $P_I$ by Lemma 1, proving the random version simultaneously for all targets. $\square$
