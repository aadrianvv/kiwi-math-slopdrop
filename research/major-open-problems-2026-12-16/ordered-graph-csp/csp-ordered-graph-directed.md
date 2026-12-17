# Directed edge pins suffice for the ordered-graph CSP dichotomy

This is an extension, not a correction, of [the named ordered-graph theorem](csp-ordered-graph-named-complete.md). It uses its notation and the two dependencies [strict predicates](csp-ordered-graph-strict-full.md) and [lex collapse](csp-ordered-graph-lex-collapse.md). The new step matters: **positive directed tests do not generally pp-define their undirected versions**. We prove the exact changes to the named proof without making that inference.

## 1. Statement

Let $\Delta=(D;<,E)$ be the countable homogeneous generic ordered simple graph, $p_{xy}$ its adjacency bit on distinct points. Define
\[
 P_b(x,y)\iff x<y\ \land\ p_{xy}=b,\quad
 U_b(x,y)\iff x\ne y\ \land\ p_{xy}=b,\qquad b=0,1.
\]
For any finite relational parameter-free first-order reduct $A$ of $\Delta$ with $<,P_0,P_1$ pp-definable, either $A$ pp-constructs $K_3$ and its CSP is NP-complete or its CSP is in P. No arity or equality-profile restriction is made.

Name just these three directed-base relations at the outset. Then $\ne$ is pp by $\exists z(P_1(x,z)\land P_0(y,z))$. In contrast, in the pure language $<,P_0,P_1$, neither $U_b$ is pp-definable. For example first identify syntactic equalities in a proposed definition. A satisfiable conjunction of directed atoms admits an injective realization on all remaining variables by extending the partial order and filling consistent edge requirements freely. For a relation containing both signs, no directed edge atom could have imposed the bit on the two free variables themselves. In an injective realization that bit can then be changed freely, a contradiction. If the free variables were identified the definition already failed.

Below put $P=\{b:U_b\text{ is pp-definable in }A\}$. We may adjoin those actual pp predicates. Nothing in the argument needs a negative definability test to solve instances once the template is fixed. The case $P=\{0,1\}$ is exactly the named theorem.

## 2. Essential operations and the bad-anchor repair

In §2 of the named theorem the essentially unary case works unchanged: a unary endomorphism preserving the directed tests is an embedding of $\Delta$. The essential-to-binary argument uses only ordered-graph automorphisms, and the minimal disjunction obstruction uses only disequality, now available. We verify the one step involving two possibly misaligned lane orientations.

Recall the setup there. An essential binary polymorphism $g$ and the opposite witnesses to the pp disjunction give, for every anchor $(a,u)$, at least one of “row bad” and “column bad”. At a row-bad anchor $g(a,v)$ is constant on
\[
 v\mathrel{\triangleright_R}u,\quad p_{vu}=b_R;
\]
at a column-bad anchor $g(w,u)$ is constant on
\[
 w\mathrel{\triangleright_C}a,\quad p_{wa}=b_C,
\]
where each sign is either $>$ or $<$, and each sign and bit are fixed **once** by the two witness types, independent of the anchors. Precisely, row-bad uses the witness $g(a,y)=g(a,z)$ for every triple $(u,y,z)$ of the prescribed type. Fix one of the endpoints different from $u$ as the variable endpoint. Two choices on its ray can use the same other endpoint by ordered free extension (or it is $u$), as in the named proof. This gives the fixed ray and its constancy. The column statement is identical with lanes exchanged.

Consider a bad row $(a,u)$ and a bad column $(a',u')$ with $a\ne a'$, $u\ne u'$. If one can choose $v$ on the row ray and $w$ on the column ray so that $a<w,\ v<u'$ or $a>w,\ v>u'$, this is impossible. Indeed fresh such points may be chosen with $p_{aw}=p_{vu'}=b$ for either bit $b$, independently of the two ray requirements. The fixed outputs $g(a,v),g(w,u')$ would have to realize both directed tests, reversing the order of the input rows in the second orientation. If the two ray directions are opposite such choices are always possible by taking extremes.

Even without the distinctness assumptions, the existence of **any** bad row and **any** bad column is impossible. With opposite ray directions take a third anchor differing from both in both entries and use it against the opposite bad type. If both ray directions are $>$, take a third anchor $(c,t)$ with $c>\max(a,a')$ and $t>\max(u,u')$. If it is row bad compare it to the original bad column, placing $w$ between $a'$ and $c$ and $v$ above $t$. If it is column bad compare it to the original bad row, placing $v$ between $u$ and $t$ and $w$ above $c$. Each comparison is aligned as required. For two $<$ directions reverse these inequalities. Since every anchor has at least one bad type, these cases exhaust the possibilities. Hence all anchors are row bad or all column bad. The connectivity argument of the named proof contradicts essentiality, proving the same binary-injection conclusion.

## 3. Lex normalization with an unrestricted opposite table

Canonize that injection and normalize its order to ordinary lex as in §3 of the named proof. Only $<$ and ordered-graph Ramsey are required in the canonization and order normalization. On pairs strict in both lanes, write $m_+(p,q)$ and $m_-(p,q)$ for the output bit according as the signs agree or disagree. The aligned table $m_+$ is idempotent by the directed tests. **No condition on $m_-$ is assumed.**

If $m_+$ is the first projection use $f(x,f(x,y))$; if it is the second use $f(f(x,y),x)$. In both cases, when both lanes are strict the outer signs agree and the output bit is $p$. The term is again an ordinary lex canonical injection, giving (L) from the lex-collapse proof. If $m_+$ is meet, use $f(x,f(x,y))$; its aligned table is meet and its opposite table is
\[
 p\wedge m_-(p,q).
\]
Thus (M) of the named proof holds: the first bit 0 forces 0 and aligned signs give meet. Join is dual. No further classification of the opposite table is needed.

The weak-shadow proof in §4 of the named theorem uses $<$, disequality and actual pp filters. In particular the sparse-chain construction in §2.3 of the strict note uses fresh witnesses on each sorted occurrence and no undirected pin across old terminals. The guarded-meet algorithm (§5 of the named theorem) uses only (M), actual occurrences and their pp projections; directed base atoms are simply occurrences with one allowed sign. It uses (M) on pairs **strict in both lanes** and makes no equality-lane bit claim. Consequently the only remaining branch is (L), for which we must supply the strict solver and retained-pair oracle.

## 4. Exactly which strict tests are available

Take the strict sublanguage of identification minors as in the lex-collapse proof using the pp disequality above. In the strict note make the following changes.

* In §3.1 start the finite list catalogue with actual named binary relations, including the $P_b$ and whichever $U_b$ are available. Reverse, intersect and take the same filtered projections as there. Use as test family the indicated filtered atoms and one- and two-atom overlaps, closing under actual directed pins and available undirected pins. Include their strict shadows as in §2.3. We never put a nonexistent undirected pin on a swap that is required to remain free.
* For adjacent feasible orders differing at a pair $e$, **all** other pair orientations are fixed. Any bit prescription away from $e$ is thus available by one of the $P_b$ in the appropriate direction. In particular a difference in the projections away from $e$ gives the same reader as before: choose a minimal outside word preventing extension on only one side, and pin all but one of its bits. This works also with an available $U_b$ on $e$ if both orders are feasible after that pin. The reader output is always a sorted port. If the swapped pair did not occur in a common atom or pin in an overlap, its swap could not change the outside fibre. In any case pp disequality is available.
* All fixed-order Boolean tests and prime conflicts in §§4–5 take place in a prescribed full strict order. Their Boolean constants are ordinary directed pins on sorted ports. In §6 the output ports of readers as well as their joining conflict ports are sorted; the unsorted comparison of a reader is its trigger, not one of the auxiliary port bits we are free to set by a directed pin. Its own graph bit is whatever its actual predicate permits. Thus the detached-wire and hardness arguments, the common-anchor alternatives of §7, and the product-of-unary-lists algorithm require no unavailable test.
* In the aligned-owner proof (§8.1), each required inclusion concerns the bits **surviving** the current adjacent swap. A failed inclusion therefore uses the minimal-pin reader above on a bit away from the swapped pair, with no prescription on the latter. This is true both for the single occurrences and for the enlarged double overlaps used by the clique oracle in the lex-collapse note. At a fixed order the directed pins still impose ordinary unary Boolean conditions. The splicing and greedy arguments are unchanged. The extreme-bit algorithm (§3.2) likewise uses only a reader away from the swapped pair, not its conditional version with arbitrary pins at that pair.

The no-reader algorithm (§3.3) is different: it did use arbitrary conditional pins on the very pair being exchanged. Its replacement follows.


## 5. The arbitrary-retained-pair oracle without readers

Assume neither reader polarity occurs and the fixed-order Boolean CSP (including Boolean constants) is in P. This proof is for **unrestricted arity**. The all-retained case gives the ordinary injective strict solver; we prove the stronger exact oracle in §3 of the lex-collapse note.

For a strict instance on $V$ take any $U\subseteq\binom V2$ of retained pairs. A solution consists of a total strict order of $V$ and one bit on each member of $U$ such that each occurrence extends to an allowed diagram in that order, with bits outside $U$ chosen privately for that occurrence. This is so even for an occurrence of a named directed atom: when its pair is forgotten it still restricts the orientation. We make **no** assumption that these projected requirements themselves are pp predicates.

Run binary-list consistency as in §3.2 of the strict note on the retained pairs only. Start with universal lists, filter every occurrence by the current lists on its retained pairs only, intersect each resulting binary projection back into the corresponding list, using a fixed reference labelling on each pair, and repeat. Every projection is of the original strict occurrence with only actual pp filters; private omitted bits are eliminated automatically by such a projection. Thus all lists arise in the same finite catalogue. A solution survives every round. Reject empty lists or empty occurrences. At stability each filtered occurrence containing a particular retained pair projects to exactly its stored list. Solve the strict temporal instance of final filtered occurrences (and forced orientations) just as before. All shadows used are shadows of actual filtered atoms. The temporal algorithm returns a total strict order $\beta$ if one exists. In particular the geodesic lemma of the strict note applies within the feasible orders of **each** such occurrence: two feasible orders are connected by feasible adjacent swaps, each pair of labels changing relative order exactly once if the endpoint orders differ on it and never otherwise.

Fix one filtered occurrence $R$, its local set $U_R$ of retained pairs, and any feasible order $\sigma$. Write $F_\sigma$ for its nonempty fibre projected to $U_R$. For adjacent feasible orders $\sigma,\tau$ swapping just $e$:
1. Their projections to $U_R\setminus\{e\}$ agree, by the minimal forbidden outside word argument in §4. In particular $F_\sigma=F_\tau$ when $e$ is not retained.
2. For any retained pair $d$, the possible bits on $d$ at an order depend only on the orientation of $d$, since a geodesic preserving this orientation never swaps $d$. Hence these possibilities are **exactly** the bits in the stored global list at that orientation: each stored state occurs at some feasible order, and geodesic transfer compares it to any other order with the same orientation. This holds in every occurrence containing $d$.
3. When $e$ is retained, fix any outside word $v$ in the common projection of (1). Define $A_v,B_v$ as the sets of bits on $e$ extending $v$ in $\sigma,\tau$, respectively. Both are nonempty. If $A_v\cap B_v=\{c\}$ then $c\in P$. Indeed, take the actual filtered predicate, impose every comparison except that on $e$, and prescribe $v$ by directed tests on sorted pairs. Existentially quantify all variables except the endpoints of $e$. Apart from orientation, the two lists of this pp binary predicate are exactly $A_v,B_v$: adjacency in the order leaves just these two possibilities, and homogeneity guarantees any pair of the indicated state. Conjoin the predicate with its argument reversal. This defines $U_c$. The same reversal test on the stored pp binary list implies that a singleton intersection of its two orientation lists also belongs to $P$.
4. If $c\in P$ and both orders allow $c$ at $e$ before $v$ is fixed, then $c\in A_v$ if and only if $c\in B_v$. Apply (1)'s argument after imposing the actual symmetric pin $U_c$ at $e$, with both orders still feasible.

For a retained swapped pair write $L_+,L_-$ for its nonempty stored orientation lists. The following update is simultaneous across all occurrences; it changes no retained bit except the one at $e$.

| Available symmetric pins | Test at $e$ | Update when the orientation changes |
| --- | --- | --- |
| none | any | flip the bit |
| only $U_c$ | $L_+\cap L_-=\varnothing$ | flip the bit (deterministic opposites) |
| only $U_c$ | $L_+\cap L_-\ne\varnothing$ | set the bit to $c$ |
| both | any | use the original named algorithm, not this update |

For no pins, (3) implies $A_v,B_v$ are either both full or opposite singletons, proving the flip. With a single symmetric pin and disjoint stored lists, the two lists must be opposite singletons so every conditional pair of lists is the same pair of opposite singletons. This case **cannot** be discarded just because $U_c$ is available. In the remaining single-pin case, (3) applied to the stored list gives $c$ in both lists; by (2) both orders in this occurrence allow $c$. Then (4) gives equal membership of $c$ in $A_v,B_v$. If both lack it, both are $\{1-c\}$, producing the missing symmetric pin by (3), a contradiction. This proves the update for every allowed outside word. The both-pins case is exactly the named theorem including its arbitrary-$U$ oracle.

To see global consistency without making a global reconfiguration assumption, suppose a projected solution exists at an order $\alpha$, with retained bits $b$. For each retained pair on which $\alpha,\beta$ disagree, apply the indicated update **once** to its entry of $b$ using the stable global lists; leave every other entry unchanged. A pair that occurs nowhere can instead receive any value. For each occurrence independently take a local feasible geodesic from its order induced by $\alpha$ to that induced by $\beta$. Along each step the projected word remains feasible by (1) and the update proof. A forgotten crossing does nothing to this word; every retained crossing changes only its own coordinate. The geodesic changes each distinct retained pair exactly as prescribed, once or never. Thus its final word is precisely the restriction of the **one global updated assignment**, regardless of local geodesic, occurrence or interaction with deterministic-opposite and set-to-$c$ steps elsewhere. No synchronized global geodesic is required.

Consequently existence at some order implies existence at the algorithm's chosen $\beta$. Test that order by the original polynomial fixed-order Boolean algorithm with separate witnesses for forgotten bits per occurrence and with unary restrictions on retained bits. The converse is immediate. This proves the oracle; in the all-retained case this directly gives strict feasibility, since total ordered graphs embed in $\Delta$ on every finite set.

## 6. Conclusion and status of the finite diagnostic

Use the preceding oracle in §4 of the lex-collapse proof. The extreme-bit and product branches there retain their own arbitrary-$U$ algorithms, and the aligned-owner case still uses only the clique oracle as explained in §4 above. The loops for equality and identification use (L), these oracles, actual shadows, and no other assumption on undirected pins. This proves §1 including all weak diagrams. A pp construction of $K_3$ over any of the pp expansions transfers by substitution. The usual finite ordered-diagram certificates give NP membership.

For reproducibility, [the three-bit diagnostic](csp-ordered-graph-directed-screen.md) independently enumerates adjacent-fibre pairs and paths with distinct crossing coordinates on three bits. It prompted inclusion of the deterministic-opposites row in the table. **No finite screen implies or is used to prove the general arity statement.**
