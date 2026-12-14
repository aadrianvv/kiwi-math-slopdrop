# Sharp first-order description length of graphs, with simultaneous depth and width bounds

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

In [§8 of *Logical complexity of graphs: a survey*](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=48), Pikhurko and Verbitsky ask for the logical length of a typical graph. They give a counting lower bound of order $n^2/\log n$ and the general $O(n^2)$ upper bound. We determine the leading asymptotic both for a typical graph and for the worst graph. We also give the sharp length tradeoff all the way down to asymptotically optimal depth and width for a uniform random graph.

Use the first-order language of simple graphs with equality and adjacency, no constants, and no counting. A definition of $G$ is a sentence true precisely on graphs isomorphic to $G$; in particular, its models are not promised to have the right size. Length counts symbols, each variable name costing one symbol. To fix leading constants, use unpunctuated prefix syntax: a binary atom has length three, a quantifier with its variable costs two, and each connective $\neg,\wedge,\vee$ costs one. The order answers are independent of customary fixed punctuation conventions. All displayed shorthands below are expanded, without sharing subformulas.

Write $L(G)$ for minimum length, and $L_D(G,d)$, $L_W(G,d)$ and $L_{DW}(G,d)$ for the minima with quantifier depth at most $d$, number of distinct variable names at most $d$, and both restrictions, respectively. All logarithms are base two. Write
$$
 h(p)=-p\log p-(1-p)\log(1-p).
$$

**Theorem.** Fix $0<p<1$ and let $G\sim G(n,p)$. With probability tending to one,
$$
 L(G)=(1+o(1))\frac{h(p)n^2}{2\log n}.
 \tag{1}
$$
In fact, simultaneously for every integer
$$
 \frac{\log n}{h(p)}+\frac{\log n}{\log\log n}\le d\le n^2,
 \tag{2}
$$
each of $L_D(G,d),L_W(G,d),L_{DW}(G,d)$ is
$$
 (1+o(1))\frac{h(p)n^2}{\log d},
 \tag{3}
$$
with uniform relative error. For arbitrary graphs,
$$
 \max_{|G|=n} L(G)=(1+o(1))\frac{n^2}{2\log n}.
 \tag{4}
$$
The worst-case analogue of (3) with $h(p)$ replaced by 1 holds for $2n\le d\le n^2$.

Thus a uniform random graph has a definition of both depth and width $(1+o(1))\log n$ and of length $(1+o(1))n^2/\log\log n$. None of these three leading estimates can be improved under that simultaneous depth and width budget. We do not assert that the lower endpoint in (2) is a necessary threshold for general $p$.

The information-bearing part of the construction has only one equality and one connective per approximately $2\log d$ bits of information. The two variable **names** in that equality refer to two different binary strings, while their **values** are determined locally by a universally chosen edge query. A decision tree shared by many such equalities makes the cost of addressing a lower-order term. The truth of the queried edge is built into the lookup, so a biconditional does not double the entire description.

## 1. Information lower bound

A sentence with $a$ atoms, $q$ quantifiers and $r$ negations has $a-1$ binary connectives. Its length is $s=4a-1+2q+r$ and it contains $2a+q\le (s+1)/2$ variable symbols, including the declarations. Up to renaming there are at most
$$
 C^s d^{(s+1)/2}
 \tag{5}
$$
such sentences of length at most $s$ and width at most $d$ for an absolute $C$: choose a syntax string with variable slots, then fill them. A sentence of depth at most $d$ can always use $d$ names without changing length, by naming each binder by its nesting level and renaming its bound occurrences accordingly. So (5) covers that case too. Without restrictions one may use $d=s$.

Put $N=\binom n2$ and $H=h(p)$. Except with probability $o(1)$ the edge count differs from $pN$ by at most $n^{3/2}$. Each labelled graph in this range has probability at most $2^{-HN+O_p(n^{3/2})}$, where subscripts on bounds denote dependence on the fixed parameter $p$. Each definition accounts for at most $n!$ labellings. With $s=\lfloor(1-\eta_n)2HN/\log d\rfloor$, where $\eta_n=(\log\log n)^{-1/2}$, (5) therefore gives a bound
$$
 2^{-\eta_n HN+O_p(n^{3/2}+n\log n+s+\log d)}
$$
on the probability of such a short definition in the edge-count range. This is exponentially small in $\eta_n n^2$, even after summing over the integers (2). Taking $d=n^2$ covers the unrestricted lower bound as well, since any shorter candidate uses at most $n^2$ names. The case $p=1/2$ gives the worst-case lower bounds.

## 2. Short vertex labels and cheap column groups

We describe a high-probability property of $G(n,p)$ independent of the sentence length budget. Write $\ell=\log n$, and take
$$
 m=\lceil \ell/H+\ell^{2/3}\rceil
$$
fixed distinct vertices as markers. The marker string of a vertex consists of its $m$ adjacency bits to these vertices. Outside the markers, the strings are independent with the product Bernoulli-$p$ law $\mu$.

Call a vertex ordinary if it is not a marker, its string $w$ has $\mu(w)\le 1/n$, and its string occurs only once among all vertices. With probability tending to one the exceptional set has size at most $n/\ell^{10}$. Indeed, for a sampled string, $-\log\mu(w)$ is a sum of bounded independent variables with mean $mH$. The probability it is below $\ell+(H/2)\ell^{2/3}$ is at most $\exp(-\Omega_p(\ell^{1/3}))$ by the bounded-variable Chernoff bound (trivial for $p=1/2$). Otherwise the probability, conditional on that string, of another nonmarker matching it is at most $2^{-(H/2)\ell^{2/3}}$. Among strings unique outside the markers at most $m$ more can match marker strings. The assertion follows by expectation and Markov's inequality.

With high probability every distinct vertex pair has at least $p(1-p)n$ distinguishing vertices, by binomial concentration on the other $n-2$ vertices and a union bound. Hence each pair has $\Omega_p(n)$ ordinary distinguishing vertices. A set of $O_p(\ell)$ ordinary landmarks distinguishes **all** pairs, by sampling that many ordinary vertices independently and taking a union bound. No extra permanent variable names are needed for these landmarks. If a landmark has unique marker string $w$, let $P_w(z)$ be the conjunction of its marker literals. The bit of a vertex $u$ at that landmark is tested by
$$
 \exists z\;(P_w(z)\land E(z,u)).
$$
The full marker and landmark strings therefore give predicates $\Lambda_i(u)$ for individual vertices of $G$, of length $O_p(\ell^2)$ and depth at most one with the markers as parameters. Only one scratch name $z$ is required.

The sentence starts by existentially quantifying the markers. Require the first two, denoted $\mathbf0,\mathbf1$, to be distinct. Require that every $\Lambda_i$ is realized exactly once and that every vertex satisfies some $\Lambda_i$. This costs $O_p(n\ell^2)$ symbols: test existence and pairwise uniqueness of the **realizations of each individual predicate**, using two universally quantified vertices for the uniqueness test. Two different labels are incompatible in any graph since the specified bit strings disagree. Thus any model has exactly $n$ vertices indexed by these labels. The markers need not be uniquely recoverable. All that matters is that in any satisfying assignment the labels have their prescribed marker bits.

We will use chunks of consecutive ordinary vertices of size at most $B$, for $1\ll B=O(\ell^3)$. We need not write long vertex names at the internal nodes of a decision tree selecting the chunk. Build a binary prefix tree on marker strings, stopping when the probability of the prefix is at most $B/n$, or at depth $m$. Every leaf has probability at least $\min(p,1-p)B/n$ for large $n$, by the splitting rule. Thus the tree has $O_p(n/B)$ nodes. A leaf stopped at depth $m$ above the cutoff contains no ordinary vertex.

With high probability every prefix $w$ of length at most $m$ has at most $C_p(n\mu(w)+\ell)$ nonmarker vertices with that prefix. Indeed the count is binomial, and the violation probability for a given prefix is at most $\exp(-c C_p\ell)$ for an absolute $c>0$ and sufficiently large $C_p$. There are at most $2^{m+1}=n^{1/H+o(1)}$ prefixes. This property works for every $B$ simultaneously.

Order ordinary vertices by the leaves of the prefix tree, arbitrarily within each leaf. Split each nonempty leaf into consecutive chunks of at most $B$ vertices, using full chunks except possibly the last. Their total number is $O_p(n/B)$. Each leaf has $O_p(1+\ell/B)$ chunks. A column vertex $v$ is now addressed by:

* the prefix, tested directly by atoms $E(v,x_j)$ with marker variables $x_j$;
* a local chunk index within the leaf and a position within the chunk, together $O_p(\log\ell)$ bits.

The latter bits are existential variables taking values $\mathbf0,\mathbf1$ inside the universal query below. Force their correct values for every ordinary $v$ with the implications from $\Lambda_i(v)$ to its preassigned bit string. This is done once, not once per row. Given these bits, one can select a chunk by the prefix tree and, at each leaf with $a>0$ chunks, a binary tree on the $\lceil\log a\rceil$ least significant local index bits. Each such tree has $O(a)$ nodes, assigning arbitrary outputs to unused codes. An internal node testing $P$ with continuations $F_0,F_1$ is written
$$
 (\neg P\land F_0)\lor(P\land F_1).
$$
It uses $O(1)$ symbols besides its two subformulas, which each occur **once**. Empty leaves can output a tautology. This gives per row an addressing cost $O_p(n/B)$ apart from the chunk outputs.

## 3. Encoding a queried bit by equality

For the uniform model set $q=1/2$. More generally take $q=\min(p,1-p)$ and let the bit queried for $(u,v)$ be $Q=E(u,v)$ when $p\le1/2$ and $Q=\neg E(u,v)$ otherwise. Off the diagonal the bit has mean $q$. Fix a budget $d$ as in (2) and put
$$
 t=\log d,\qquad b_0=\lfloor t-20\log t\rfloor.
$$
Only large $n$ are considered. For $q=1/2$ put $b=b_0$ and use the dictionary of all binary words of length $b$. For $q<1/2$ take
$$
 b=\left\lfloor\frac{b_0}{h(q+t^{-1/4})}\right\rfloor
$$
and use the dictionary of words of length $b$ with at most $(q+t^{-1/4})b$ ones. Here $q+t^{-1/4}<1/2$ eventually. Its size is at most $2^{b_0}$ by the binomial entropy bound. In both cases
$$
 b=(1+o(1))t/H,\qquad 2^{b_0}\le d/t^{20}.
 \tag{6}
$$
In the biased case also keep a fallback dictionary of all words of length $b_0$.

Take $s=\lceil t^2\rceil$ slots per chunk, each holding $2b$ bits, so $B=2bs$. A row of the adjacency table in a given chunk is a string of queried bits $Q$, padded with zeros at the end if necessary. A slot normally consists of two consecutive dictionary words, say $a$ and $a'$. For every slot $j$ and dictionary word $a$ prepare two variables $X_{j,a}$ and $Y_{j,a}$. Their values depend only on $Q$ and the position of $v$ within its chunk, **not** on the row or which chunk was selected. Force these values as follows:

* Outside slot $j$, let $X_{j,a}=\mathbf0$ and $Y_{j,a}=\mathbf1$.
* In the first half of slot $j$, at offset $r$ in that half, set $X_{j,a}$ to the bit $a_r$ and every $Y_{j,a}$ to $Q$.
* In the second half, at its offset $r$, set every $X_{j,a}$ to $Q$ and $Y_{j,a}$ to the bit $a_r$.

A prescription to equal a bit means equality to the corresponding marker; equality to $Q$ uses the two implications from $Q$ and $\neg Q$. In particular the single atom
$$
 X_{j,a}=Y_{j,a'}
 \tag{7}
$$
is false outside slot $j$. Within the slot it is true exactly when the queried bit agrees with the corresponding entry of the concatenation $aa'$.

If one of the two words is not in the dictionary, divide the slot into subslots of length $2b_0$, padding the last if necessary, and use the fallback dictionary with identical rules, indexed by slot and subslot. The tests refer only to actual positions of the slot, so a last subslot shortened by padding does not overlap the next slot. This uses $O_p(1)$ equalities per exceptional slot, since $b/b_0=O_p(1)$. In the uniform case no fallback is needed.

All these variables are existentially quantified **once** inside the universal query. There are $O_p(s2^{b_0})$ of them. Each prescription is readily written using $O(B\log B)$ symbols, by listing the position bit patterns $0,\ldots,B-1$ with their required outputs. Take enough bits to represent these positions; on exceptional vertices, where no chunk address is required, the bits can be set to zero. Thus the total length for preparing the variables is
$$
 O_p(s2^{b_0}B\log B)=o(n^2/t)
 \tag{8}
$$
uniformly for (2), since $B=O_p(t^3)$, $t\to\infty$ and $d\le n^2$. No gate or lookup table is a new relation symbol.

## 4. Few fallback slots

For clarity, we prove the needed typical-word bound **uniformly over all orderings**, avoiding any independence assumption about how the markers were chosen. The assertion is automatic for $q=1/2$. For $q<1/2$, fix a subset of vertices, a linear ordering of it, and a partition into consecutive chunks of size at most $B$. Consider all rows indexed by the subset, in all chunks. Ignore the slot containing the diagonal position in each row for this estimate. Each remaining word uses independent Bernoulli-$q$ bits and possibly trailing zeros. Its probability of missing the dictionary is at most
$$
 \exp(-2 b t^{-1/2})\le\exp(-c_p\sqrt t)
$$
by the binomial deviation bound. We only count slots having an actual position; if the partition has at most $C_p' n/B$ chunks for a fixed sufficiently large $C_p'$, there are $O_p(n^2/b)$ such slots. Include the at most $n$ diagonal slots among the exceptions. The mean number of exceptional slots is $o(t^{-1/4}n^2/b)$.

Changing one independent unordered edge bit affects at most two slots. By the bounded-differences inequality, the probability of exceeding $t^{-1/4}n^2/b$ exceptions is at most
$$
 \exp\left(-\Omega_p\left(\frac{n^2}{b^2\sqrt t}\right)\right).
$$
There are at most $2^{O(n\log n)}$ choices of subset, order and interval partition, and at most $n^2$ budgets. Since $t\le2\ell$, the union bound tends to zero. Therefore the extra number of equality atoms needed by the fallback is $o(n^2/t)$ simultaneously in the constructed tables. This remains true if diagonal slots are merely counted as exceptions for the estimate, but use the main dictionary when they fit.

## 5. The defining sentence and its length

Enforce all edges and nonedges incident to exceptional vertices directly by the label predicates. For example for a specified pair use the universal implication from its two labels to the required literal. The cost is $O_p(n(n/\ell^{10})\ell^2)=o(n^2/t)$. We now specify the rest using one subformula of the form
$$
 \forall u\,\forall v\,\exists(\text{address bits})\,
 \exists(\text{lookup variables})\;
 \bigl(\text{address and lookup prescriptions}\ \land\
       \text{row tests}\bigr).
 \tag{9}
$$
The row tests can be bypassed for an exceptional column $v$ using a disjunction of its possible labels. Otherwise use the conjunction over ordinary rows $i$ of implications from $\Lambda_i(u)$ to the decision tree of Section 2 for that row. The total additional cost for labels and address prescriptions is $O_p(n\ell^2)$.

In the tree for row $i$, if every column of a chunk is at or before $i$ in the ordinary order, output a tautology there. Otherwise encode the **whole** chunk for row $i$, even the part at or before $i$ if present. Its output is the disjunction of the equalities (7) for all slots with actual positions, replacing any bad slot by the disjunction of its fallback equalities. Exactly the equality for the queried position's slot or subslot is capable of being true. So that disjunction requires precisely that the graph's queried bit equal the prescribed bit. This is a test of agreement, not an expression for the stored bit that would have to be repeated to compare it to $Q$.

The target graph realizes the sentence with the chosen markers. Conversely in any model of the sentence the labels give a bijection with the target vertex set. The marker prefix tests and the forced address bits select the assigned chunk and position for each ordinary column. For each pair of distinct ordinary vertices the query in increasing order enforces the prescribed edge status. The remaining pairs were specified directly, and the graphs are simple. Hence the label bijection is an isomorphism.

The row-by-row selected chunks contain altogether at most $N+nB$ actual entries: only one chunk per row can add positions at or before its diagonal. For each selected chunk we need at most one partially filled slot. The number of selected chunks over all rows is $O_p(n^2/B)$. By Section 4 the number of equality atoms in the outputs is thus at most
$$
 \frac{N+nB}{2b}+O_p(n^2/B)+o(n^2/t)
 =\frac{N}{2b}+o(n^2/t).
$$
Each costs three symbols and at most one disjunction symbol. The decision trees themselves, including unused outputs, cost $O_p(n^2/B)=o(n^2/t)$. All other costs, including quantifiers, are lower order by Section 2 and (8). This gives
$$
 L\le 4\,\frac{N}{2b}+o(n^2/t)
       =(1+o(1))\,\frac{H n^2}{\log d}.
$$

Both the depth and the number of names used are at most
$$
 m+O_p(\log\ell)+O_p(s2^{b_0})
 \le m+O_p(\log\ell)+O_p(d/t^{18}).
$$
The decision trees add no quantifier depth, and the scratch name in the labels can be reused throughout. The bound is below $d$ uniformly in (2): for $d\le 2\ell/H$ the slack after $m$ is $\Omega(\ell/\log\ell)$, and for larger $d$ it is $\Omega(d)$. This proves (3) and, at $d=n^2$, (1).

## 6. Worst case, and the depth scale

For an arbitrary graph, use the construction with the full dictionary ($q=1/2$, independent of the graph). In place of the markers and landmarks, existentially name the $n$ vertices by $x_1,\ldots,x_n$, requiring $x_1\ne x_2$ and using these two names as the Boolean values. Require that every vertex equals some $x_i$. Distinctness costs only $O(n\log n)$ symbols: universally query a vertex $v$, existentially choose $\lceil\log n\rceil$ Boolean bits, and require for each $i$ that $v=x_i$ implies those bits spell $i-1$. Coincident names would give incompatible requirements. Use labels $u=x_i$.

Take arbitrary consecutive chunks of length $B$ except possibly the last. In (9) give the column its global chunk number and position in $O(\log n)$ existential bits, forced by implications from the labels. Use an ordinary binary decision tree on the chunk number, of size $O(n/B)$ per row. No graph-specific hypotheses or exceptional rows are now needed. The length bound is $(1+o(1))n^2/\log d$; depth and width are at most $n+O(\log n)+O(d/t^{18})\le d$ for $2n\le d\le n^2$. At $d=n^2$ this proves (4).

Finally, at $p=1/2$ the order of the lowest depth and width in our construction is asymptotically best possible by the standard extension-property argument. For
$$
 k=\lfloor\log n-3\log\log n\rfloor
$$
with high probability every prescription of adjacency to at most $k$ distinct vertices has a realizing vertex outside them: a union bound is at most
$$
 \sum_{j=0}^k\binom nj2^j\exp(-(n-j)2^{-j})=o(1).
$$
A graph with the same property exists on $n+1$ vertices by the same bound. These nonisomorphic graphs agree on every sentence using at most $k+1$ variable names. Indeed, after forgetting any one of the variables there are at most $k$ represented vertices, and any new choice can be matched by repeating an existing mate or using the extension property. This back-and-forth invariant proves agreement by formula induction. It excludes depth at most $k+1$ as well. Together with (3), this proves the simultaneous assertion following the theorem. $\square$

## Reference

O. Pikhurko and O. Verbitsky, [*Logical complexity of graphs: a survey*](https://arxiv.org/abs/1003.4865), arXiv:1003.4865 (2010), Contemporary Mathematics **558** (2011), 129–180. See the [symbol-count convention in §1](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=4) and the [typical-length question in §8](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=48). The separate problem of exhibiting an explicit family with a large length lower bound is not addressed by the counting argument here.
