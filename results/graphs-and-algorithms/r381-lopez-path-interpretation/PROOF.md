# Extracting paths by embedding-preserving MSO interpretations

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

The general case uses the structural argument in the companion draft [G].

## 1. Scope

All graphs are finite, simple and undirected. Embeddings are induced, and finite vertex labels are preserved exactly. Write $\mathrm{Label}_Q(\mathcal C)$ for the class with arbitrary labellings by $Q$. Use simple MSO interpretations: a sentence selects the inputs, a unary formula selects the output vertices from the input, and a binary formula defines the output edges. Only vertex sets are quantified in addition to vertices. Call such an interpretation **embedding-preserving** when every embedding between selected inputs restricts to an embedding of their outputs.

**Theorem.** For any class $\mathcal C$ of finite graphs the following are equivalent.

1. Some finite label set makes $\mathrm{Label}_Q(\mathcal C)$ fail to be well-quasi-ordered.
2. For some finite label set $Q$ there is an embedding-preserving MSO interpretation on $\mathrm{Label}_Q(\mathcal C)$ with image exactly the class of all finite paths.

Neither heredity nor a width bound is assumed. One may equivalently use failure for some wqo set of labels in (1), with embeddings allowed to increase those labels.

**Source and convention.** Lopez [L, p. 2, §2 p. 4, Conjecture 26 p. 16] uses finite label sets for “labelled-wqo”, allows a selection sentence, and asks for the equivalence for an arbitrary graph class, using the phrase “order-preserving MSO-interpretation”. We prove the forward implication with preservation of the actual maps, not merely of comparisons. This distinction matters to the converse: if *only* comparison of outputs is required whenever the inputs compare, the equivalence is false, as shown in §6. The conjecture itself does not spell out this distinction; compare also [L, §3.1 p. 7] on order preservation of maps from forests.

Dumas and Lopez [DL, Conjecture 3, §2, Theorem 6] refer to [L, Conjecture 26] in asking for an **existential first-order** transduction of all paths from any hereditary non-2-wqo class. Outputs other than paths are allowed there. They treat bounded clique-width. Our general proof does **not** give that existential FO conclusion: §4 genuinely uses monadic set quantification in the construction. The directed-distance case in §3 does give the existential FO conclusion on its own.

## 2. Reduction

The implication (2) to (1) is immediate with the stated convention. For each path of order at least two take a selected input giving that path, and add one bit marking the two output endpoints in the input. An embedding preserving the expanded labels must send the path to a consecutive interval of the target path containing both its endpoints. Thus distinct orders are incomparable.

For the other direction pass to the hereditary closure $\mathcal H$ of $\mathcal C$. Failure of wqo for any given label order persists. We use the following alternative for $\mathcal H$:

* **Long directed distances.** For some finite alphabet $\Sigma$ and table $F:\Sigma^2\to\{0,1\}$, possibly asymmetric, there are arbitrarily large finite directed distances on members of $\mathcal H$ coloured by $a:V\to\Sigma$, using the arcs
  $$
  u\to v\quad\Longleftrightarrow\quad u\ne v\ \text{ and }\ [uv\in E]\ne F(a(u),a(v)).
  $$
* **Large patterns.** For every $m,r$ the class contains an $(m,r)$ Brignall–Cocks pattern as in [D, Definition 3.1], recalled in §4.

Here is the precise dependency. If neither holds then $\mathcal H$ satisfies (D) of [G] and is pattern-free. The proof of [G, Proposition 4] gives bounded rank-width under exactly these two hypotheses: apply the separator lemma [D, Lemma 5.1] with bound $k$, put $s=k+1$, take the bounded-witness size $b(s)$ of [G, Lemma 3] and partition a sufficiently large well-linked set into $2s+b(s)+1$ ordered parts in the sense of the separator lemma. That is, the partition of the whole vertex set meets the well-linked set in every part. Take first and last $s$ representatives as terminals. The witness preserving cut-rank at least $s$ between those terminal sets misses a middle part. The separator at that part gives a separating cut of rank at most $k$ on the witness, a contradiction. Now [G, Proposition 5] gives wqo for every wqo label order. This proves the alternative, even starting with the stronger choice of labels in (1). We use [G] as a proposed dependency, not as an established literature result.

In either case we may colour the desired induced subgraph inside a member of $\mathcal C$ and give all other vertices a separate outside label. All formulas ignore outside vertices.

## 3. Long directed distances

Along a directed shortest path, in its order, a forward arc exists exactly between consecutive positions. This remains true on any interval of the path. Consider the words of colours on all these intervals. Take an inclusion-minimal subalphabet supporting words of arbitrarily large length. There is $R\ge1$ such that in words on that subalphabet every interval of length $R$ contains every letter of the subalphabet: otherwise one letter is absent from arbitrarily long intervals, contrary to minimality.

If $F$ is symmetric there (restricted to this alphabet), the arc relation on such a word already gives an undirected path. Otherwise choose letters $a,b$ with $F(a,b)\ne F(b,a)$. Set $T=4R$. For any $n\ge1$ choose a sufficiently long word and mark $n$ positions spaced exactly $T$ apart, with at least $R$ positions to spare at both ends. Use these marked positions as output vertices. Join two distinct output vertices if there are directed walks of length at most $T$ in **both** directions in the whole word. This is existential FO, since the arc test is quantifier-free and the length bound is fixed.

Forward distance equals the gap in positions. To go backwards between consecutive marks, walk forward from the later mark to an occurrence of $a$ among the next $R$ positions, jump to an occurrence of $b$ within the $R$ positions just before the earlier mark, then walk forward to that mark. The jump exists: the arc in the opposite direction is a forbidden forward shortcut and the two table entries differ. The walk uses at most $2R+1\le T$ steps. Thus we obtain precisely the path. These vertex and edge tests are preserved by every labelled embedding of inputs, regardless of how they were coloured.

## 4. Large patterns

An $(m,r)$-pattern has $r$ layers of $m$ vertices each, with a common column index set $[m]$. Each layer is complete or independent, and each two nonconsecutive layers are completely joined or completely nonjoined. Between consecutive layers adjacency compares the two column indices by one of
$$
 =,\quad\ne,\quad<,\quad\le,\quad>,\quad\ge.
$$
We use mixedness as in [D, Claim 3.4] and [G, §3]: a third vertex is *mixed* to a pair if it is adjacent to exactly one of the two. The issue is that an arbitrary input colouring need not exhibit a pattern. We must preserve output maps even between such inputs, without quantifying over a pairing of the layers.

### 4.1. A represented strip

For a prescribed order $n\ge1$ use an $(m,n)$-pattern with $m\ge3n$. Select three vertices $x_i,y_i,d_i$ in each layer $0\le i<n$. Their roles are $X,Y,D$ respectively. On $X,Y$ record the layer residue modulo three and the type of the comparison to the next layer: $M$ for equality or disequality, $I$ for the four order comparisons, and $E$ at the last layer. Mark the first $X,Y$ vertices as initial. This is a fixed finite palette.

We arrange a symmetric table $H(i,j)$, not supplied as labels, as follows. All adjacencies between distinct retained vertices of layers $i,j$ have bit $H(i,j)$, except for the following toggles between consecutive layers:

* after type $M$, toggle $x_i x_{i+1}$ and $y_i y_{i+1}$;
* after type $I$, toggle $x_i x_{i+1}$ and $x_i y_{i+1}$.

In particular no edge incident with a $D$-vertex is toggled. The diagonal of $H$ records within-layer adjacency.

To realize this, use rational indices, finally replacing the at most $3n$ distinct values by their order ranks. Maintain the index order $d_i<y_i<x_i$ or its reflection. At type $M$ copy the $x,y$ indices and choose a fresh dummy index on the same outer side as the old dummy. At type $I$, in the displayed orientation choose
$$
 d_i<y_i<x_{i+1}<y_{i+1}<x_i<d_{i+1}
$$
and reflect the whole chain in the other orientation. At type $M$ only the two prescribed pairs have equal indices. At type $I$ only the two prescribed comparisons go against the common strict direction. This proves the claimed table for all six comparisons.

### 4.2. A monotone formula

On an arbitrary labelled graph, for a subset $S$ of non-outside vertices do the following **inside the induced labelled graph on $S$**. For $x$ in role $X$ say that $y$ is a mate if $y$ is in role $Y$, has the same residue and type, and agrees with $x$ on adjacency to every $D$-vertex. The initial flag is tested separately.

Define $R_S(x,z)$ by the following first-order conditions:

1. $x,z$ are of role $X$, and the residue of $z$ is that of $x$ plus one modulo three.
2. $x$ has a mate.
3. For **each** mate $y$ of $x$, the vertex $z$ is mixed to $x,y$ and there exists some $Y$-vertex of the residue of $z$ mixed to $x,y$ as well.

The $Y$-witness in item 3 may depend on $y$. In particular we do **not** require it to be a mate of $z$.

Define a directed output step $x\Rightarrow z$ when there is such a set $S$ containing $x,z$ and initial vertices $u,v$ of roles $X,Y$ in $S$ such that $v$ is a mate of $u$, $x$ is reachable from $u$ by $R_S$ (including length zero), and $R_S(x,z)$ holds. Reachability is MSO: every subset of $S$ containing $u$ and closed under $R_S$ must contain $x$. Use all $X$-vertices of the input as output vertices and symmetrize the directed steps for the edge formula.

Every labelled induced embedding of arbitrary inputs preserves these steps: transport $S$ to its exact image and use the isomorphism on those induced subgraphs. Even the universal mate and reachability tests transport, since they are wholly internal to $S$. Testing mates on the ambient graph instead would not give this argument.

### 4.3. No missing or spurious steps on represented strips

First use the entire strip for $S$. Certainly $y_i$ is a mate of $x_i$. For any $i<n-1$, consider **any** mate $y_j$ of $x_i$. By testing the dummy $d_h$ for every $h$ we obtain $H(j,h)=H(i,h)$. Also $j\equiv i\bmod 3$ and their outgoing types agree. The edge of $y_j$ to $x_{i+1}$ has baseline value: the residue rules out a step backwards from $j$, and a forward toggle from a $Y$-vertex never goes to an $X$-vertex. Thus $x_{i+1}$ is mixed to $x_i,y_j$.

For type $I$ the same argument works with $y_{i+1}$ in place of $x_{i+1}$ since no forward toggle starts at $y_j$. For type $M$, use $y_{j+1}$: its edge to $y_j$ is toggled, its edge to $x_i$ is not (by residues and type $M$), and the two baseline bits agree. Hence $R_S(x_i,x_{i+1})$ in every case. Reachability from $x_0$ now gives all desired steps.

Conversely let $S$ be **any** witness to a step in the represented strip. The initial pair must be $x_0,y_0$. Along an $R_S$ walk from $x_0$ we claim by induction that at step $i$ the vertex is $x_i$ and that $y_i\in S$. Indeed $y_i$, once present, is still a mate of $x_i$ on the restricted dummy tests. Apply item 3 to this particular mate. The next $X$ and its required mixed $Y$-witness can only be in layer $i+1$: other than the neighbouring layers all vertices are uniform to the pair, and the preceding layer has the wrong residue. Thus they are $x_{i+1},y_{i+1}$, and there is no step out of the final layer. Applying this induction through the asserted edge proves that no spurious step occurs. It does not require arbitrary mates on a restricted strip to be genuine layer partners.

## 5. Selection

In both constructions the raw vertex and edge tests are preserved by all labelled embeddings. Add the MSO sentence saying that the output is a nonempty path. This is expressible by connectedness, maximum degree at most two and existence of a vertex of degree at most one, substituting the interpretation formulas. Every path occurs by the represented inputs above. If the empty path is included, also allow empty output and use only outside labels to realize it.

The selection sentence need not be upward closed. Between two selected inputs an embedding still restricts to an injective edge-preserving map of paths, hence an induced embedding: a simple walk without repeats in a path follows consecutive positions in one direction. This proves the theorem.

## 6. Order preservation of comparisons alone

For clarity, suppose instead that one requires only $I(A)\subseteq_i I(B)$ whenever selected $A\subseteq_i B$, allowing an unrelated output embedding. Even a labelled-wqo hereditary class then admits a surjective such interpretation. Take the hereditary closure of the half-graphs on vertices $a_i,b_i$ with $a_i b_j$ an edge exactly for $i\le j$, and no other edges. For any finite labels the class is wqo by Higman's lemma: encode the two possibly absent vertices of each index by their labels or an absence symbol, and a subsequence embedding of the resulting words gives an induced labelled embedding.

Colour vertices with two colours and select inputs in which the first colour class is nonempty and strictly linearly ordered by inclusion of open neighbourhoods. Output that class with edges between consecutive elements of this order. All tests are FO. Every nonempty path occurs by taking the first colour on all $a_i$ of a whole half-graph. Comparison of inputs cannot decrease the size of this colour class, so implies comparison of the output paths. It need not preserve consecutive elements. Thus a mere order-homomorphism formulation has a negative answer; the forward construction above proves the stronger map-level conclusion that gives an actual obstruction.

## References

* [L] A. Lopez, [Labelled Well Quasi Ordered Classes of Bounded Linear Clique-Width](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.70/LIPIcs.MFCS.2025.70.pdf#page=16), MFCS 2025, 70:1–70:17.
* [DL] M. Dumas and A. Lopez, [Well-Quasi-Ordered Classes of Bounded Clique-Width](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.38/LIPIcs.LICS.2026.38.html), LICS 2026, Conjecture 3, Theorem 6 and §2.
* [D] J. Duron, N. Mählmann and S. Toruńczyk, [Hereditary 2-WQO Graph Classes Have Bounded Clique-Width](https://arxiv.org/pdf/2607.10939), §§2–5.
* [G] [Two distinguished vertices suffice for labelled well-quasi-ordering of hereditary graph classes](../../../projects/named-points-countable-completions/pouzet-two-named-vertices/PROOF.md), companion research draft, especially §§4–5.
