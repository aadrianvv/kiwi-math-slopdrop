# A strongly connected three-colouring with no tricoloured tetrahedron

**Theorem.** For every integer \(N\ge 30\), there is a three-colouring of the triples of an \(N\)-element set such that all three colours connect every pair of vertex-pairs by a strong path, but no four vertices support triples of all three colours.

This disproves [Leader and Tan, *Connected Colourings of Complete Graphs and Hypergraphs*, arXiv:1402.2087v2, Conjecture 3.4, PDF p. 9](https://arxiv.org/pdf/1402.2087v2#page=9), and the proposed higher-uniformity statement in Conjecture 4.3 at \(r=3\). Their paper was posted in 2014 and published online in 2015 ([journal record](https://doi.org/10.1007/s00373-015-1537-2)). Their Lemma 3.3 already obtains this avoidance property for the weaker requirement that every pair be covered by each colour. Their Theorem 3.1 gives strong connectivity with four colours while avoiding a four-coloured four-set, a different conclusion. Here each colour is strongly connected on **all pairs**, and a four-set never has even three colours. The broad partition idea has antecedents in that paper; the construction below coordinates two nested orientations to obtain strong connectivity with all three colours. Targeted searches did not find an earlier counterexample to Conjecture 3.4. No assertion about the least possible \(N\) or every \(r>3\) is made.

## 1. The colouring

Partition the vertices into five top blocks indexed by \(\mathbb Z/5\mathbb Z\). Split each top block into three fine blocks indexed by \(\mathbb Z/3\mathbb Z\), with at least two vertices in each fine block. Thus every \(N\ge 30\) is allowed. Denote the top block containing fine block \(i\) by \(t(i)\).

Orient a red top cycle \(A\to A+1\) on the five top blocks, and a blue fine cycle \(i\to i+1\) among the three fine blocks within each top block. For distinct fine blocks \(i,j\), define the directed colour \(b(i,j)\) by
\[
 b(i,j)=
 \begin{cases}
 R,&t(i)\to t(j)\text{ on the top cycle},\\
 B,&t(i)=t(j)\text{ and }i\to j\text{ on their fine cycle},\\
 G,&\text{otherwise}.
 \end{cases}
\]
In particular every pair of different fine blocks has at least one green direction. If their top blocks differ by \(\pm2\) modulo five, both directions are green. The graph of these top pairs is itself a five-cycle.

The colour of an unordered triple is as follows.

1. All vertices in one fine block: green.
2. Two vertices in fine block \(i\) and one in fine block \(j\ne i\): \(b(i,j)\).
3. Three different fine blocks: red when their top blocks are all different, and blue when their top blocks are all the same. If exactly two of them have top block \(A\) and the remaining one has top block \(D\), use red if \(A\to D\) on the top cycle, and blue otherwise.

## 2. No four-set has all three colours

The patterns of fine-block multiplicities \(4,31,22,1111\) immediately use at most two colours. For \(31\), the three triples with vertices from both blocks all use the same directed colour. For \(22\), there are only the two opposite directed colours. In \(1111\) all triple colours are red or blue.

For the remaining pattern \(211\), let the repeated fine block be \(i\), and the other two be \(j,k\). The two triples with three distinct fine blocks have the same colour \(d\). The other two have colours \(b(i,j),b(i,k)\). We need only check that when these last two differ, \(d\) is one of them.

- If all three top blocks are distinct, each directed colour is red or green, and \(d=R\).
- If all top blocks are the same, each directed colour is blue or green, and \(d=B\).
- If \(t(j)=t(k)\ne t(i)\), the two directed colours coincide.
- Otherwise, say \(t(i)=t(j)=A\) and \(t(k)=D\ne A\). If \(A\to D\), then \(b(i,k)=R=d\). If not, \(b(i,k)=G\), and the other directed colour is blue or green, so differing colours include \(B=d\).

These are all possibilities.

## 3. Every colour is strongly connected

Use the graph on unordered pairs of actual vertices in which the three pairs of any triple of colour \(c\) are joined to one another. Connectivity of this graph is equivalent to the original strong-path condition: a graph path induces successive triples sharing its intermediate pair, and conversely a sequence of colour-\(c\) triples sharing pairs gives a graph path. Repeated successive triples can be dropped.

It suffices to prove connectivity on **pair types**, the unordered multisets \(\{i,j\}\) of fine blocks, allowing \(i=j\). Put edges between types whenever they occur together in one of the triple patterns used below. This implication does not rely just on contracting fibres: a pattern \((i,j,k)\) of three different fine blocks yields a connected graph on the union of all three full pair-type fibres. For example, an \(ij\) pair can change its \(i\) endpoint via its shared \(jk\) pair, and can change its \(j\) endpoint via its \(ik\) pair. Similarly the pattern \((i,i,j)\) connects the full \(ii\) and \(ij\) fibres: at fixed \(y\) in block \(j\), all pairs \(\{x,y\}\) with \(x\) in block \(i\) are mutually adjacent, and a pair of two distinct vertices of \(i\) joins these components for different choices of \(y\). Every pair inside \(i\) participates. Thus connectedness of the pair-type graph using just these kinds of patterns implies connectedness of the entire actual pair graph.

**Green.** Every cross type \(\{i,j\}\), \(i\ne j\), joins at least one of \(\{i,i\},\{j,j\}\), since at least one direction is green. If the two top blocks differ by \(\pm2\), it joins both. The green double-direction connections therefore link all diagonal types into one component: the top-pair graph of difference \(\pm2\) is connected, and between two such top blocks every pair of fine blocks has both directions green.

**Red.** Among cross-top types, triples in three different top blocks give one connected component. To see this, first vary either fine block of a pair while fixing the other by going via a fine block in a third top block. The unordered pairs of distinct top blocks are themselves connected under moves replacing one top block by a third. Now any pair type with two distinct fine blocks \(i,j\) in the same top block \(A\) joins the cross-top component via a triple with a fine block in \(A+1\). The two fine blocks in \(A\) are the majority, so this triple is red. Any diagonal type \(\{i,i\}\) joins a cross-top type via \(b(i,j)=R\) with \(t(j)=t(i)+1\).

**Blue.** In each top block the triple of its three different fine blocks is blue, connecting its three distinct internal pair types. The blue oriented fine cycle joins every corresponding diagonal type to one of these. For a cross-top pair, if there is a red arrow \(A\to D\), extend the pair by a different fine block in \(D\). The majority \(D\) does not send a red arrow to \(A\), so this blue triple joins the cross-top pair to the internal component of \(D\). If the two top blocks differ by \(\pm2\), there is no red arrow in either direction and one can extend into either top block to get blue. These cross-top pairs connect all top components because the difference-\(\pm2\) graph is connected. Every cross-top pair thus belongs to the one blue component.

All three graphs are connected, which finishes the proof.
