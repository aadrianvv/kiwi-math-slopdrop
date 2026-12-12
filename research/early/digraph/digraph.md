# The number of minimal strong digraphs through the linear term

For [David Galvin’s question](https://mathoverflow.net/q/368346), let $A_{n,m}$ count strongly connected simple digraphs on $[n]$ with $m$ arcs such that deleting any arc destroys strong connectivity. Oppositely directed arcs are allowed. Put $A_n=\sum_m A_{n,m}$. With natural logarithms we obtain
$$
 \log A_n=2n\log n-2n\log\log n+(\log 2-2)n+o(n).                 \tag{1}
$$
In fact, for every sequence $2\le d=o(n)$,
$$
 \log A_{n,2n-d}=n\log(n+d^2/2)-d\log d+o(n).                    \tag{2}
$$
The two terms inside the first logarithm reflect a transition at $d$ of order $\sqrt n$ between bidirected trees and paths of length two with freely chosen endpoints. In a uniform minimal strong digraph the deficit $2n-m$ divided by $2n/\log n$ tends to one in probability. An asymptotic equivalent for $A_n$ itself remains open here.

See also the [relative estimate near maximum arc count](triangle-fans.md) and [typical structure](typical.md).

The basic arc bound $m\le 2n-2$ follows by taking spanning out- and in-arborescences rooted at the same vertex. Their union is strong, so it equals the entire graph. Recall also that an arc is essential precisely when there is no alternate directed path from its tail to its head.

## 1. Removing bidirected trees

Fix the two arborescences above with root $r$. For $x\ne r$ write $f(x)\to x$ and $x\to g(x)$ for their respective parent arcs. Exactly $d-2$ arcs are shared. Let $C$ contain the root and all endpoints of shared arcs, so $|C|\le 2d-3$.

**Claim.** All values of $f(x)$ and $g(x)$ for which $f(x)\ne g(x)$ belong to a set $H_0$ of size at most $3|C|$ containing $C$.

For $a\notin C$, its incoming out-tree arc is essential for reaching $a$ from $r$ because its deletion leaves the in-tree intact. Indeed reaching $a$ would restore all out-tree routes. Dually its outgoing in-tree arc is essential for reaching $r$ from $a$. Thus every in-tree descendant of $a$ is also an out-tree descendant, since otherwise the out-tree path to that descendant followed by the in-tree path up to $a$ would avoid the first arc. By reversal the descendant sets agree. Descendants include the vertex itself.

Suppose $a=f(x)\ne g(x)=b$ and $a\notin C$. Then $x$ is an in-tree descendant of $a$, whence $b$ is a strict in-tree descendant of $a$ and also an out-tree descendant of $a$. So $b\in C$, since otherwise $x$ would similarly be a descendant of $b$ in both trees, impossible with out-tree parent $a$.

For each fixed $b\in C$ there is at most one possible such $a\notin C$ in the given graph. Indeed two would be ancestors of $b$ in the in-tree. Write $a'$ for the one strictly below the other $a$. It lies below $a$ in the out-tree too. Take the out-tree path to $a$, then $a\to x\to b$, then the in-tree path to $a'$. This avoids the out-tree parent arc of $a'$ because $x$ lies strictly below $b$ in the in-tree, $b\ne a'$, and the parent arc is unshared. This contradicts essentiality. Reversing proves the other bound, giving the claim.

The bidirected edges are exactly the pairs with $f(x)=g(x)$. Indeed the two opposite arcs must be in different trees since neither tree can contain both. They form a forest rooted toward their common parents, with roots $r$ and the vertices with unequal parents. In each component meeting $H_0$ retain its root, the marked vertices of $H_0$, and the branch points of the subtree joining them to the root (vertices having at least two children in that subtree). Let $H$ be the resulting retained set, of size $h=O(d)$ since branch points are bounded by the number of marked vertices. In each component missing $H_0$ retain only its root, outside $H$.

Prune all pendant subtrees off the joining subtrees or lone retained roots. Suppress unretained internal vertices on the remaining bidirected paths, replacing each such path by one bidirected edge. All removed vertices had only bidirected incident arcs. Indeed every unpaired arc is an arborescence parent arc at some vertex with unequal parents, its other endpoint in $H_0$. Pruning and suppression preserve strong connectivity and essentiality. A bypass in the reduced graph would lift to a bypass in the original, and for a compressed arc it would bypass the first arc of the corresponding path by returning along its reverse from the far endpoint. The same argument excludes duplicate arcs. Each vertex removed reduces the arc count by two.

Write $b$ for the number removed. The reduced graph therefore consists of

* $h=O(d)$ vertices of $H$ with $e=2h-d$ direct arcs between them,
* $t=n-b-h$ further labelled vertices each on a single path $a\to x\to b'$ with both endpoints in $H$.

Indeed those further vertices are precisely the lone roots outside $H$, which have unequal parents and cannot serve as endpoints of unpaired parent arcs for others. In particular $h\ge d/2$.

For a fixed reduced labelled graph and fixed removed labels, the original graphs are covered by
$$
  n^b\,\exp(o(n))                                                   \tag{3}
$$
possibilities whenever $d=o(n)$. To see this, orient the retained bidirected forest toward its retained roots, recording the orientation in at most $2^h$ ways. For each expanded edge from child $y$ toward parent $z$ with nonempty interior, delete the undirected link between its last internal vertex and $z$, marking that internal vertex. Delete the unexpanded retained forest edges too. The full bidirected forest now has exactly one retained vertex per component. It can be encoded by a parent in $[n]$ for each of the $b$ removed vertices. For each mark the root of its new component identifies $y$, hence also the missing link to $z$. There are at most $h$ marks, recordable in $\sum_{j\le h}\binom nj=\exp(o(n))$ ways. All unpaired arcs are unchanged, proving (3).

## 2. Bounding the possible endpoint pairs

On $H$ let $E$ denote the direct arcs and $P$ the digraph of ordered pairs used by the $t$ paths, ignoring repetitions. Each member of $E$ remains essential in the strong union after the paths are replaced by arcs. In particular no pair of $P$ coincides with a member of $E$. Write $q$ and $c$ for the numbers of strong and weak components of $P$, including isolated vertices.

We show
$$
                       e\le q+c-2.                                \tag{4}
$$
For each $i\in E$ delete it and take the cut given by the set reachable from its tail. Exactly $i$ leaves this set. Every strong component of $P$ lies entirely on one side. Form the square matrix $M$ indexed by $E$ whose row $i$ records for each direct arc whether it leaves $(+1)$, enters $(-1)$, or stays on one side $(0)$ of that cut. Thus $M$ has rank at most $q-1$, by factoring through the incidence matrix on the strong components. Give every arc of the union positive circulation weight, for example by summing a cycle through each arc. Scale each column of $M$ by its arc weight. The resulting matrix has positive diagonal and nonpositive off-diagonal entries. Each row sum is nonnegative, and is zero exactly when no arc of $P$ crosses that cut, by flow balance.

Call those zero-sum rows tight. They have rank at most $c-1$ by factoring instead through the incidence matrix on weak components. Consider all inclusion-minimal nonempty sets of tight rows with entries supported on their own indices. Such sets are disjoint, since nonempty intersections preserve the property. Choosing one row from each gives independent rows by disjoint supports and positive diagonals, so there are at most $c-1$ sets. Remove the chosen rows and corresponding columns. The remaining principal submatrix is nonsingular. Otherwise take the indices attaining maximal absolute value in a nonzero null vector. Diagonal dominance forces all these rows to be tight with entries supported on these indices even in the full matrix. They therefore contain a minimal set missing the chosen rows, a contradiction. Thus $e\le\operatorname{rank} M+c-1$, proving (4).

Within a weak component having $h_i$ vertices and $q_i$ strong components of sizes $s_j$, pairs must point forward in a topological ordering of the strong components or stay within one. This allows at most
$$
 \frac12\left(h_i^2+\sum_j s_j^2\right)
 \le \frac12\left((2h_i-q_i)^2+h_i\right)
$$
pairs, since $\sum_j s_j(s_j-1)\le h_i(h_i-q_i)$. Put $w_i=2h_i-q_i-1\ge0$. By (4), $\sum_i w_i=2h-q-c\le d-2$. Summing gives at most $d^2/2+O(d)$ pairs.

For counting, we need this restriction with only $\exp(o(n))$ possible descriptions, uniformly when $d=o(n)$. Set $L=\lceil\log(n/d)\rceil$ and $R=\lceil h/L\rceil$. Group entire weak components of size at most $R$ greedily into bins of size at most $2R$ by closing each bin as soon as it reaches $R$. Allow all pairs inside each bin. Keep the larger weak components separate. Within each larger weak component keep every strong component of size greater than $R$ as a separate bin, and group runs of smaller strong components in topological order by the same rule. Allow all pairs within a bin, and all forward pairs between bins of this weak component. There are $O(L+1)$ bins overall, since the short final bins are bounded in number by a constant times one plus the number of large components of both kinds. The extra pairs allowed total $O(hR)$. Descriptions require only a weak group index and an ordered bin index at each vertex, hence $\exp(O(h\log(L+2)))=\exp(o(n))$ possibilities. Consequently the assignments to the $t$ path vertices are covered by
$$
                 \exp(o(n))\,B^t,\qquad
                 B=d^2/2+O(d+d^2/L),                              \tag{5}
$$
where we take the error positive with a sufficiently large absolute constant.

## 3. Upper bound

Choose the removed labels in $\binom nb$ ways and choose $H$ among the other labels in $\exp(o(n))$ ways. For fixed $h$ there are at most
$$
         \binom{h^2}e\le \exp(O(d))\,d^e
$$
choices of direct arcs, using $h=O(d)$ and $e\log(d/e)=O(d)$ when $e>0$. Multiply by (3) and (5). Summing over $b$ with $h$ fixed costs at most
$$
 \exp(o(n))\,d^{2h-d}\sum_{b=0}^{n-h}\binom nb n^b B^{n-h-b}
 \le \exp(o(n))\,d^{2h-d}(n+B)^{n-h},
$$
since $\binom nb\le\binom nh\binom{n-h}b$ and $\binom nh=\exp(o(n))$. As $d^2/(n+B)\le 2$, the $h$-dependent factor can be absorbed in $\exp(o(n))$. Also $\log(n+B)=\log(n+d^2/2)+o(1)$ uniformly along every sequence considered. Summing over $h$ gives the upper bound in (2).

## 4. Lower bound

For $d\ge3$ use $h=d-1$ fixed labels and order them arbitrarily, writing the vertices in order as $1,\ldots,h$ for convenience. Insert the $h-1$ backward arcs $i+1\to i$. Of the other $n-h$ labels, reserve one for the path $1\to x\to h$. Each other label can either be used for a path $i\to x\to j$ for any $i<j$, or set aside for a bidirected forest. If $b$ labels are set aside, take any labelled forest rooted at all the $n-b$ vertices already used, with exactly one such root per component, and use both directions of every forest edge.

The result is strong. Every backward arc is essential since it alone goes backward across the corresponding cut of the chain (the paths run forward, and forest vertices can be assigned to their roots). Each path arc is essential by its internal vertex after stripping pendant trees, which cannot create any bypass. Each forest arc is essential by its bridge cut. There are $2n-d$ arcs. The choices are recoverable by discarding all bidirected edges and reading the chain on the prescribed labels and the two neighbors of each path vertex.

The rooted forest formula gives $(n-b)n^{b-1}\ge n^b/n$ choices, including the empty forest when $b=0$ (for instance add a new vertex adjacent precisely to the roots and use the Prüfer code and symmetry of its neighbor set). Summing gives
$$
 A_{n,2n-d}\ge \frac{h!}{n}\left(n+\binom h2\right)^{n-h-1}.
$$
Replacing $\binom h2$ by $d^2/2$ costs $O(nd/(n+d^2))=o(n)$ in the logarithm. Since $\log(h!)=d\log d+O(d)$ and $d\log(1+n/d^2)=O(\sqrt n)$, this gives (2). For $d=2$ the $n^{n-2}$ bidirected trees suffice.

## 5. Optimization

The crude arc-set bound gives $\log A_{n,2n-d}\le (2n-d)\log n+O(n)$, so any maximizing sequence has $d=o(n)$ by (2) at $d=\lfloor 2n/\log n\rfloor$. A maximizing sequence also has $d\ge n/(\log n)^2$, by (2) and the same comparison. On this remaining range write $x=d\log n/n$. Then (2) becomes
$$
 \log A_{n,2n-d}=2n\log n-2n\log\log n+
            n(2\log x-\log 2-x)+o(n),
$$
using $d\log(n/d)=o(n)$. The function in parentheses tends to minus infinity at either end and is uniquely maximized at $x=2$. This gives (1) on summing over at most $n$ choices, and the same argument shows an exponential gap outside any fixed neighborhood of $2$, proving concentration.

## Background and scope

[OEIS A130768](https://oeis.org/A130768) tabulates small counts, and Galvin's 2020 question displayed no posted answer on checking. See [García-López and Marijuán](https://arxiv.org/abs/1004.4827) for construction and generation of minimal strong digraphs, and [Arcos-Argudo, García-López and Pozo-Coronado](https://doi.org/10.1016/j.dam.2018.06.022) for structure. [Pérez-Giménez and Wormald](https://arxiv.org/abs/1005.1285) count ordinary strong digraphs. [Wave 46.8](../../../partials/wave-46-8-minimally-strong-digraph-log-asymptotics/PROOF.md) in this project established the leading logarithm and a lower bound with the second term. The new conclusions here include the matching upper bound, the linear correction and the uniform dense estimate.

Searches covered Galvin's page, OEIS, this project, the solved-conjectures collection, 2026 arXiv math.CO and math.PR titles, zbMATH, DataCite, Zenodo and GitHub README results, including variants of minimal strong digraphs and nearly reducible matrices. Work on algorithmic enumeration of minimal strong subgraphs and local expansions of a fixed digraph has a different aim. The October 2026 title on extremal arc bounds for minimally strongly $k$-connected digraphs concerns $k\ge2$ according to its abstract and is not used. We located no matching estimate. The searches are incomplete, with limited result pages and some failed queries.
