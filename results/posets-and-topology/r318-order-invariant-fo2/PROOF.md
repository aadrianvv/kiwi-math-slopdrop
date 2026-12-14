# Eliminating the order from globally order-invariant two-variable logic

See the [review report](../../../review/reports/r318.md) for proof scope and prior work. Zeume and Harwath asked whether every order-invariant two-variable first-order property on finite structures can be defined in first-order logic without the auxiliary order. See [§7, Question 4 of their 2016 paper](https://informatik.rub.de/wp-content/uploads/Zeume/ZeumeH2016-fo2invariant-ext.pdf#page=24). The question is restated in [Bednarczyk and Grange, 2025, pp. 2 and 26](https://lmcs.episciences.org/15442/pdf#page=2).

**Theorem.** Let $\tau$ be a finite relational signature, possibly with constants, and $<$ a fresh binary symbol interpreted as a strict linear order. Suppose $\varphi\in\mathrm{FO}^2[\tau\cup\{<\}]$ is a sentence whose truth on every finite $\tau$-structure is independent of the order chosen. Then there is a first-order $\tau$-sentence $\theta$ such that
$$
 (A,<)\models\varphi\quad\Longleftrightarrow\quad A\models\theta
$$
for every finite $A$ and every linear order on it. The translation is effective on invariant inputs. More generally the same holds relative to a class of finite structures axiomatized by a two-variable sentence without the auxiliary order.

The conclusion is containment in **unrestricted** first-order logic, not in two-variable logic without order. The global hypothesis matters: we do not claim a collapse relative to arbitrary promise classes, a claim contradicted by the tree-like class of Bednarczyk and Grange. In particular there is no conflict with their negative relative result. [Bednarczyk, Kojelis and Szymański (2026)](https://arxiv.org/abs/2610.20937) address decidability of invariance, including order-successor invariance, rather than the present elimination of the auxiliary order from expressive power.

We first replace the order by a bounded sequence of unary layers. The construction does not preserve every order. It finds layers such that **every** way of breaking their ties works, and gives a two-variable certificate of that fact. Opposite outputs on two such certificates would then be an ordinary two-variable satisfiability problem, without order axioms. The finite-model property and ordinary first-order interpolation finish the proof.

## 1. Seven layers for a directed graph

A layering of a finite set $V$ assigns each vertex an integer color, with the color classes ordered by their integers. A refinement splits classes into ordered subclasses, preserving all strict comparisons between old classes. A linear refinement breaks every tie.

For a loopless directed graph $D$ on $V$, call a layering safe for $D$ if whenever $u$ has an outneighbor tied with it, it has both a strictly earlier and a strictly later outneighbor. Safety is preserved by every refinement.

**Lemma.** Every finite loopless digraph has a safe layering with at most seven layers. Given any previous layering, one can refine it to be safe for $D$ by using at most seven subclasses per old class.

**Proof.** In an acyclic digraph, process the vertices in reverse topological order. Assign each vertex a color from $\{1,2,3\}$ different from both the minimum and the maximum of the colors of its outneighbors, ignoring the restriction for an empty list. All these outneighbors have already been colored. At most two colors are forbidden. A tied outneighbor now implies there are outneighbors on both sides.

For an arbitrary digraph take an inclusion-maximal set $S$ inducing an acyclic digraph. In the remaining set take another inclusion-maximal such set $T$. Write $R=V\setminus(S\cup T)$. Every vertex outside $S$ has an outneighbor in $S$, since otherwise adding it could not create a directed cycle. Likewise every vertex of $R$ has an outneighbor in $T$. Put the three layers for $S$ first, the single layer $R$ next, and the three layers for $T$ last. Vertices of $R$ have outneighbors on both sides. A tie inside $S$ or $T$ is already dealt with inside that set. Finally, to refine a given layering use this construction separately on the induced digraph in each old class. $\square$

## 2. A two-variable test for safe evaluation

Use only the two variable names $x,y$. Rewrite universal quantification using negation and existential quantification. Let $m$ be the number of occurrences of quantified subformulas with exactly one free variable, and $c$ the number of constant symbols. Set
$$
 K=(c+1)\,49^m .
$$
Use fresh unary predicates $\mathbf P=(P_1,\ldots,P_K)$ forming a partition into layers; empty layers are allowed. Require that a layer containing the value of a constant be a singleton. Constants may coincide. These requirements use only two variables. Write $a\prec b$ for strict comparison by layer, a quantifier-free disjunction of $P_i(a)\land P_j(b)$ with $i<j$, and $a\sim b$ for being in the same layer.

We specify an order-free translation $\widehat\varphi_{\mathbf P}$ together with a test $\mathrm{Good}_\varphi(\mathbf P)$. Both are ordinary two-variable formulas. For atoms replace the auxiliary order by $\prec$ and keep everything else; commute the translation with Boolean connectives. For a closed quantified subformula $\exists v\,\psi(v)$ use $\exists v\,\widehat\psi(v)$, including vacuous cases. For an occurrence with one remaining free variable $u$ write
$$
 q(u)=\exists v\,\psi(u,v),\qquad \{u,v\}=\{x,y\}.
$$
Use the **guarded** translation
$$
 \widehat q(u)=
 \exists v\,\bigl((u=v\lor\neg(u\sim v))\land\widehat\psi(u,v)\bigr).
 \tag{1}
$$
This avoids treating a pair of different tied points as if it were a pair in a strict linear order. The guard keeps the point itself and all points in other layers.

For this occurrence, form two more versions $\psi^+(u,v),\psi^-(u,v)$ of the matrix. Treat each maximal quantified subformula inside $\psi$ as a unit and replace it by its already constructed translation. Such a unit is closed or has only one free variable. In the remaining Boolean combination of atoms and these units, translate order atoms as before **except** direct comparisons between the two distinct variable names $u,v$. For these use the truth values under $u<v$ in $\psi^+$ and under $v<u$ in $\psi^-$. That is, $u<v$ becomes true and $v<u$ false in the first version, with the opposite replacements in the second. Comparisons internal to a quantified unit are not altered by this operation. This distinction is essential with the reuse of variable names.

In addition to the partition and singleton conditions, $\mathrm{Good}_\varphi(\mathbf P)$ requires, at each such occurrence, the sentence
$$
 \forall u\,\forall v\
 \Bigl(
  u\ne v\land u\sim v\land\bigl(\psi^+(u,v)\lor\psi^-(u,v)\bigr)
  \ \longrightarrow\ \widehat q(u)
 \Bigr).
 \tag{2}
$$
The right side binds its own $v$, shadowing the outer $v$. No third variable is needed. The test says that a tied candidate that could witness the existential under either ordering must already have an alternative in (1). In particular the test does not require the layer relation itself to be linear.

**Correctness of the test.** On any good layering, in every linear refinement, all closed and all one-free-variable quantified occurrences have their translated truth values. This holds pointwise for the latter. Prove it from the inside out. The maximal quantified units of a matrix have their translated values by induction. On a self-pair or a pair in different layers, all remaining direct comparisons agree with the layer translation; this includes comparisons with constants by the singleton condition. On a distinct tied pair the actual matrix truth is given by the appropriate one of $\psi^+$ and $\psi^-$. Thus every witness admitted by (1) is genuine, and a genuine witness omitted by (1) implies (1) by (2). For a closed quantification the matrix has at most one free variable, so after the inner units have been evaluated only comparisons involving at most one free variable and constants remain. They agree directly, and no guard is needed. The same reasoning applies to the outer Boolean structure of the sentence. In particular
$$
 (A,\mathbf P)\models\mathrm{Good}_\varphi(\mathbf P)
 \quad\Longrightarrow\quad
 \bigl((A,<)\models\varphi\iff(A,\mathbf P)\models\widehat\varphi_{\mathbf P}\bigr)
 \tag{3}
$$
for every linear refinement $<$.

## 3. Existence of a good layering

Every finite $A$ has a good layering with at most $K$ layers. This assertion makes **no** invariance assumption on $\varphi$.

Start with separate singleton layers for the distinct values of the constants and one layer for everything else, in any order. Process all quantified occurrences from the inside out. Maintain the following invariant for every processed occurrence: its translated values are fixed under all further refinements, agree with the actual values in every linear refinement, and its condition (2), when applicable, persists under all further refinements. Here a translation on any intermediate layering means the same definitions using its current comparisons. The numbering or the insertion of empty layers makes no difference.

A closed quantification needs no refinement by the single-variable observation in Section 2. At a one-free-variable occurrence $q(u)$, all maximal quantified units of the matrix already have stable values. Make two loopless digraphs $D^+,D^-$ on the domain. For distinct $a,b$ put an arc $a\to b$ in the respective graph if $\psi^+(a,b)$ or, respectively, $\psi^-(a,b)$ holds. These two digraphs do not change under subsequent refinements: the inner units are fixed, direct comparisons between the two variable names were assigned stipulated values, and all other order comparisons are fixed by the singleton condition or compare a term with itself.

Refine by the lemma first for $D^+$ and then for $D^-$. The cost is at most $7^2$ subclasses per old class; safety for the first graph persists after the second refinement. Now a tied $D^+$-outneighbor of $a$ implies a strictly later $D^+$-outneighbor. This latter vertex witnesses (1), since its comparison with $a$ realizes the stipulated direction. A tied $D^-$-outneighbor similarly gives a strictly earlier witness. This proves (2), and proves it on every refinement by persistence of safety. Every witness of (1) is stable, since self-pairs and strict comparisons stay as they are and the inner units are fixed. If a new witness were to appear after splitting a tie, its ordered direction would have been one of the two arc tests on the former tie, which already implied (1). Thus the translated truth is fixed in both directions. The same argument for a linear refinement shows agreement with the actual existential, completing the induction. There are only $m$ steps that can split layers, so the final layering fits the claimed budget.

## 4. Removing the unary predicates

Suppose now that $\varphi$ is order-invariant on all finite models of a fixed order-free $\tau$-sentence $\chi$ in $\mathrm{FO}^2$. For the unrestricted finite case take $\chi$ to be true. Let $\mathbf Q$ be a disjoint fresh copy of the layer predicates. The following implication is valid on all finite structures in the expanded vocabulary:
$$
 \chi\land\mathrm{Good}_\varphi(\mathbf P)\land\widehat\varphi_{\mathbf P}
 \quad\Longrightarrow\quad
 \bigl(\mathrm{Good}_\varphi(\mathbf Q)\to\widehat\varphi_{\mathbf Q}\bigr).
 \tag{4}
$$
Indeed, refine the two good layerings independently to linear orders. Equation (3) and invariance give the same answer for both.

The negation of (4) is an **ordinary two-variable sentence**, with no built-in orders or other semantic restrictions on its predicates. By the [finite-model property of two-variable logic](https://doi.org/10.1002/malq.19750210118) it cannot have an infinite model either. Thus (4) is valid in ordinary first-order semantics. By [Craig interpolation](https://doi.org/10.2307/2963594) there is a first-order sentence $\theta$ in the common vocabulary, hence in $\tau$, such that the left side entails $\theta$ and $\theta$ entails the right side. The interpolation used here is neither a finite interpolation theorem nor an interpolation theorem for the two-variable fragment.

For a finite $A\models\chi$ there exists a good layering by Section 3. If $\varphi$ holds in a linear order, invariance and (3) make the left side true using that layering for $\mathbf P$, so $A\models\theta$. Conversely, if $A\models\theta$, use a good layering for $\mathbf Q$ on the right. This gives $\widehat\varphi_{\mathbf Q}$, and then $\varphi$ for a linear refinement and hence every order. This proves the equivalence. Given an invariant input one can find the interpolant effectively, for instance by enumerating sentences in the common vocabulary and proofs of the two required implications.

For clarity, constants and unrestricted relation arities do not obstruct the finite-model step. One can also see it directly as follows. In a model of any ordinary relational two-variable sentence, record at each point its atomic one-type including constants and the truth values of all one-free-variable subformulas, after replacing universal quantifiers by negated existentials. There are finitely many records. Keep each uniquely realized record's single element; these include all named elements. For every other realized record choose a prototype, and include among the prototypes any further nonunique-record witnesses selected for the true one-free existential subformulas of the kept elements. For each prototype make three pools of copies, indexed cyclically by $0,1,2$, each of size greater than the number of existential occurrences. Use the actual diagrams on the kept elements and between each copy and the kept elements according to its prototype.

For each copy in pool $i$ and each true one-free existential occurrence at its prototype, choose an actual witness in the original model. Self-witnesses and kept witnesses are already available. For any other witness, assign the actual ordered pair diagram of prototype and witness to the copy and a fresh-for-this-copy target of the witness's record in pool $i+1$ modulo three. Different requests from that copy use different targets; no pair is assigned in reverse by another request because of the three pools. Fill unused pairs by any actual pair of distinct elements with the same two records, possible even for equal records since then the record is nonunique. These assignments are consistent: a pair diagram includes both argument orders, its one-point restrictions are fixed, and tuples using more than two distinct **unnamed** elements cannot be tested with two variables and constants. Interpret any such remaining tuples arbitrarily. Every record is retained and all chosen witnesses exist, while false existential tests stay false since all pair diagrams with their endpoint records were realized originally. Induction on subformulas, using the retained set of records for closed quantifications, proves the finite-model claim.

The argument uses the usual nonempty-domain convention. If empty structures are allowed, their answer can be treated separately by the empty-domain test and any nullary facts. Free answer variables can likewise be treated as constants when invariance is required for every assignment, then restored as free variables in the resulting first-order formula. $\square$

## References

* T. Zeume and F. Harwath, [*Order-Invariance of Two-Variable Logic is Decidable*, §7, Question 4](https://informatik.rub.de/wp-content/uploads/Zeume/ZeumeH2016-fo2invariant-ext.pdf#page=24), LICS 2016, extended version.
* B. Bednarczyk and J. Grange, [*About the Expressive Power and Complexity of Order-Invariance with Two Variables*](https://lmcs.episciences.org/15442), Logical Methods in Computer Science **21** (2025), no. 1, article 30. See their [summary of the open question](https://lmcs.episciences.org/15442/pdf#page=2) and [conclusion](https://lmcs.episciences.org/15442/pdf#page=26).
* M. Mortimer, [*On languages with two variables*](https://doi.org/10.1002/malq.19750210118), 1975.
* W. Craig, [*Three uses of the Herbrand–Gentzen theorem in relating model theory and proof theory*](https://doi.org/10.2307/2963594), 1957.
