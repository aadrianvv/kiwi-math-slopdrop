> **ID:** `Wave 46.1` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2023
> **Target / Source:** [MathOverflow 445777](https://mathoverflow.net/q/445777)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. An 11-vertex noncomplete class-H graph answers the edited existence question; the infinite family is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Answers MO 445777 positively for the edited class H (hence also for the original class G): the complements of the Andrásfai graphs on 6r−1 vertices, r ≥ 2, are noncomplete members, with chromatic number 3r. The three-deletion matching property used is also a case of Zhang–Sun's theorem on 3-factor-critical vertex-transitive graphs.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-46-1.md)

---

# Noncomplete graphs with all prescribed neighborhood color classes

**Answer to [Alma Arjuna, MathOverflow 445777](https://mathoverflow.net/questions/445777/example-of-graph-with-strange-property?r=31) (April 2023, target sharpened to the class H in September 2023).** The stronger class H in the edited question does contain noncomplete graphs. The complement of each Andrásfai graph on $`6r-1`$ vertices, $`r\ge2`$, is an example, with chromatic number $`3r`$. In particular the 11-vertex example has chromatic number 6. The neighborhood condition is realized for *every* vertex and *every* nonempty independent subset of its neighborhood, not just those occurring in a previously given optimal coloring.

**Statement.** Colorings are proper colorings with $`\chi(G)`$ colors. The edited question (revisions of September 2023) defines $`G\in\mathcal H`$ if for every vertex $`v`$ and every nonempty independent set $`S\subseteq N(v)`$ there is an optimal coloring $`c`$ in which no vertex other than $`v`$ has color $`c(v)`$ and $`S=c^{-1}(\alpha)\cap N(v)`$ for some color $`\alpha`$, and asks whether some noncomplete graph lies in $`\mathcal H`$. **Theorem.** For every $`r\ge2`$ the complement $`G`$ of the Andrásfai graph on $`N=6r-1`$ vertices is a noncomplete graph in $`\mathcal H`$ with $`\chi(G)=3r`$. Since $`\mathcal H\subseteq\mathcal G`$ (rename colors), this also gives noncomplete members of the original class $`\mathcal G`$.

## Matching criterion

Let $`F`$ be triangle-free of odd order $`N\ge5`$, have diameter 2, and have a perfect matching after deleting any three vertices. Put $`G=\overline F`$. All color classes of $`G`$ have size at most two, and the pairs are exactly the edges of $`F`$. Thus $`\chi(G)\ge(N+1)/2`$. For any $`v`$, the graph $`F-v`$ has a perfect matching: choose any edge $`xy`$ of $`F-v`$ and add it to a perfect matching of $`F-\{v,x,y\}`$. An edge exists because $`F`$ has diameter 2 and the three-deletion property gives edges on at least two surviving vertices. The matching colors all remaining vertices in pairs, so equality holds and $`v`$ is alone in this optimal coloring.

Now fix the independent set $`S\subseteq N_G(v)`$.
- If $`S=\{x,y\}`$, use the $`F`$-edge $`xy`$ in the matching of $`F-v`$; it extends by the three-deletion property.
- If $`S=\{x\}`$, then the nonadjacent vertices $`v,x`$ of $`F`$ have a common neighbor $`y`$ in $`F`$. Extend the edge $`xy`$ to a perfect matching of $`F-v`$. The color class $`\{x,y\}`$ meets $`N_G(v)`$ exactly in $`x`$, since $`y`$ is adjacent to $`v`$ in $`F`$.

These exhaust the nonempty independent sets. In each case $`v`$ stays alone with the exact requested neighborhood trace.

## Explicit family and self-contained matching argument

Take even $`k\ge4`$, $`N=3k-1`$, and put an edge on $`\mathbb Z/N\mathbb Z`$ whenever the positive clockwise gap is $`1\bmod 3`$. This rule is undirected since $`N\equiv2\bmod3`$. It defines the usual Andrásfai graph (rescaling the standard generator set $`\{k,k+1,\dots,2k-1\}`$ by multiplication by 3). The graph has the ordinary cycle, is not complete, and is triangle-free: the three clockwise gaps of a triangle would each be $`1\bmod3`$ but must sum to $`N`$. It has diameter 2: in the standard generator coordinates, for a nonzero nonadjacent offset $`x`$, by reflection it is enough to take $`1\le x\le k-1`$. Then $`k+x`$ is adjacent both to $`0`$ and to $`x`$.

Delete three vertices from the ordinary cycle. The intervening paths have even total length in vertices. If all three are even, use alternating cycle edges on each. Otherwise two paths have odd order. They are consecutive in cyclic order among the three intervening paths, and they face each other across one deleted vertex. If either has at least three vertices, take the facing endpoint of the other odd path and the vertex two places inward from the facing endpoint of the longer odd path. Their clockwise distance in one direction is 4, so they are adjacent in $`F`$. Removing these two vertices leaves all path pieces even, and matching along them completes the matching.
 
The only remaining case is two odd paths each of size one. Start the cyclic labels so that the deleted vertices are $`0,2,4`$ and the singletons $`1,3`$. Use the edges $`(1,5)`$ and $`(3,10)`$, with positive gaps $`4`$ and $`7`$. This is possible for $`N\ge11`$. The ranges $`6,\dots,9`$ and $`11,\dots,N-1`$ have even sizes, and their consecutive pairs complete the matching. This proves the claimed three-deletion property for every even $`k\ge4`$.

## Prior work and what is new

The question (Math.SE 4660329, March 2023, and MO 445777, April 2023, edited to the class $`\mathcal H`$ in September 2023) has no answer on either site; the comments give necessary conditions only. The published question's weaker necessary conditions (vertex/edge criticality, neighborhood restrictions) are not claimed. The Andrásfai graphs are classical; see [Łuczak–Polcyn–Reiher](https://arxiv.org/abs/2002.01498). Their three-deletion matching property also follows from the more general known theorem of [Zhang–Sun](https://arxiv.org/abs/1212.3940) (H. Zhang and W. Sun, *3-factor-criticality of vertex-transitive graphs*: a connected vertex-transitive graph of odd order at least 5 is 3-factor-critical if and only if it is not a cycle); the Andrásfai graphs are circulants, hence vertex-transitive, and are not cycles for $`N\ge11`$. The explicit matching argument above is a self-contained replacement. The specific construction answering the prescribed-neighborhood optimal coloring question is the contribution. No matching answer located in the original/unanswered thread, parallel discussion, or indexed literature and public proof/Lean searches. No minimum order or minimum noncomplete chromatic number is asserted.

## Reproducibility

The proof is by hand; the 11-vertex case is checked in Lean ([`Wave46_1`](../../../formalization/KiwiLean/Wave46_1.lean), theorem `noncomplete_class_H`). The script is **SANITY-ONLY**: `python3 checks/check-color-neighborhood-odd-complement.py` (Python 3, standard library, under 1 s) verifies the two neighborhood cases by exhaustive perfect-matching search for $`N=11,17,23`$, all three-vertex deletions through $`0`$ for these orders, and the explicit matchings of the case analysis for every deletion $`\{0,a,b\}`$ and every $`N=11,17,\dots,101`$. Expected last line, exit 0: `29880 direct 3-deletion perfect-matching witnesses up to order 101.`
