# A well-quasi-ordered graph age containing Rado's order

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r246.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## 1. Statement

All graphs here are simple and unlabelled, with the induced-subgraph order $\le$. The age of a graph is the class of all its finite induced subgraphs up to isomorphism.

**Theorem.** There is a countable graph $G$ whose age is well-quasi-ordered but not better-quasi-ordered. In fact its age contains an order-isomorphic copy of Rado's order, and $G$ has countably many induced subgraphs with pairwise incomparable ages.

This gives a negative answer to Pouzet and Zaguia [PZ, Problem 2] in the signature of a single graph. The class is **hereditary** and even an age, not just a chosen list of finite graphs realizing a particular order. The antichain in the last assertion is of subages (and hence of countable graphs), not of finite members.

This is different from the ABK question about decomposing a wqo into countably many bqo pieces [ABDP]. Our age, like every countable poset, is trivially such a union, by singletons. The question here concerns bqo of the whole age. There is no dependence on a general $\sigma$-bqo result.

## 2. A periodic refinement of power cliques

Fix distinct odd primes $p_1,p_2,\dots$. Give the positive integers auxiliary letters as follows.

* Odd positions get two letters alternately, according to their residue modulo four.
* At a position $x$ of exact 2-adic valuation $h\ge1$, use the letter $(h,1)$ if $p_h\mid x$ and $(h,0)$ otherwise. All these letters are distinct from the two odd-position letters.

Write $a(x)$ for this letter. The graph $G$ on the positive integers has the edges
$$
 x\sim y
 \quad\Longleftrightarrow\quad
 x\ne y\ \text{ and }\ (|x-y|=1\ \text{ or }\ a(x)=a(y)).
$$
Letters and position order are not part of the graph signature. Equal letters occur at distance at least four. In particular an edge between consecutive positions lies in no triangle: a common neighbour would require equal letters at distance one or two, or a triangle in a path. Every triangle is therefore contained in one letter class. The same holds for every clique of size at least three, by considering its triangles.

We verify wqo of the entire age. This adapts the power-graph argument of Lozin, Razgon and Zamaraev [LRZ]. Every finite interval of letters recurs with bounded gaps. Indeed each of its odd positions repeats with period four, and a position of valuation $h\ge1$ repeats with period $2^{h+1}p_h$. Translate the interval by multiples of a common multiple of those finitely many periods. Therefore every sufficiently long interval contains a translated copy of any given finite restriction of $G$: repeat its entire span.

Consider any infinite sequence of finite restrictions, choosing an actual occurrence of each. Split each chosen vertex set into its maximal runs of consecutive positions. If run lengths are unbounded, the first restriction embeds in a later one by recurrence. Otherwise choose $b$ so that every run has length less than $2^b$, with $b\ge1$. Call the letters on multiples of $2^b$ high, all others low. The low alphabet is finite and each run contains at most one high letter.

Encode each run by its full word, replacing any high letter by a single placeholder. There are finitely many run types. Record:

1. the multiset of types of runs without a high letter;
2. the multiset, indexed by the distinct high letters actually used, of the multisets of run types containing that letter.

Use equality on types, and compare multisets by injections on occurrences taking each entry to a greater or equal entry. Finite multisets over a wqo are wqo by Higman's lemma, by first listing the elements. Applying this twice and taking products gives a comparison of an earlier record with a later one. It maps distinct source high letters to distinct actual high letters in the target, and all runs in any one group into distinct actual runs of the matching types in the same target group. The first multiset handles all other runs. The positionwise maps preserve and reflect both equality of letters and consecutiveness: the low letters are recorded literally, and distinct runs are separated by a gap in each occurrence. Hence the comparison gives an induced embedding. This proves wqo.

## 3. Repeated intervals with incompatible centres

For each $i\ge1$ construct infinitely many disjoint intervals of radius $2^i$, leaving at least one unused position between consecutive intervals in this family. Their centres $u$ have pairwise distinct exact 2-adic valuations $s>i$ and satisfy
$$
 u\equiv 0\pmod{p_h}\quad(1\le h<i),\qquad
 u\equiv 2^i\pmod{p_i}.
 \tag{1}
$$
For each successive choice of $s>i$, impose also $u\equiv 2^s\bmod 2^{s+1}$. The Chinese remainder theorem permits arbitrarily large choices, ensuring positive positions throughout and the required separation. Different families need not be disjoint.

Within the family for $i$, the letters at each fixed nonzero offset $z$ with $|z|\le 2^i$ coincide across all intervals. Indeed $v_2(u+z)=v_2(|z|)\le i$; at positive valuation the letter is determined by (1) and $z$, and at odd positions by $u\equiv0\bmod 4$ and $z$. The centre letters, on the other hand, are all distinct and never occur off centre in this family. Importantly,
$$
 a(u-2^h)=a(u+2^h)\quad(1\le h<i),
 \qquad
 a(u-2^i)\ne a(u+2^i).
 \tag{2}
$$
For $h<i$ neither position is divisible by $p_h$, whereas for $h=i$ the left position is divisible by $p_i$ and the right one is not.

For $1\le i<j$ write $X_{i,j}$ for the graph induced by the first $2j+3$ intervals of the family for $i$. This is not a disjoint union of graphs: the equality cliques extend across the gaps.

**Key claim.** If $i<j$, $k<l$, $k\le j$ and $i\ne k$, then
$$
 X_{i,j}\not\le X_{k,l}.
$$

**Proof.** Suppose there is an induced embedding. The $2j+3$ source centres are independent. Outside its centres the target uses at most $2k+2$ letters (two odd-position letters and at most two for each valuation from 1 to $k$). Since vertices of one letter form a clique, some source centre must map to a target centre.

Each letter used off centre in the source gives a clique of size at least $2j+3$, by repetition of its position across the intervals. It must map within a single target letter by the triangle observation. Distinct such source letters must map to distinct target letters: take occurrences in two different intervals, giving a nonedge which would become an edge if the two image letters coincided. The chosen target centre is the only occurrence of its letter, so none of those repeated cliques can use its letter.

Follow the entire source interval about the centre just chosen. Consecutive off-centre positions have distinct letters, hence their images have distinct letters. The same is true for the two edges incident with its centre by the singleton observation. Consequently every one of these edges must map to a consecutive-position edge, not a letter edge. Injectivity forces the walk to proceed with step $+1$ throughout or step $-1$ throughout, inside a single target interval because of the gaps. The centres align.

If $i>k$ this is too long. If $i<k$ the two source endpoints are nonadjacent by (2), whereas their images at offsets $\pm 2^i$ from the target centre are adjacent by (2), even under reversal. This is again impossible. $\square$

## 4. The bad barrier and the full order embedding

For the standard barrier formulation of bqo, see [ABDP, Definitions 4.1, 4.4, 4.7 and 4.8]. The set of increasing pairs of positive integers is a barrier: none contains another and every infinite subset has a pair as its initial segment. Its shift-related pairs are exactly $(i,j)$ followed by $(j,k)$ with $i<j<k$. A bqo requires every map from this barrier to have at least one such pair giving a weak increase. But the key claim gives
$$
 X_{i,j}\not\le X_{j,k}\qquad(i<j<k).
$$
Thus the age is not bqo, already failing at the barrier of lexicographic order type $\omega^2$.

For the stronger assertion, recall Rado's order on increasing pairs:
$$
 (i,j)\le_R(k,l)
 \quad\Longleftrightarrow\quad
 (i=k\ \text{and }j\le l)\quad\text{or}\quad j<k.
$$
Choose an infinite set $I$ of indices successively, requiring that for each new $k$ every interval of radius $2^k$ contain copies of all $X_{i,j}$ with $i<j$ among previously chosen indices. This is possible by recurrence applied to finitely many fixed finite spans. On pairs from $I$, if $j<k$ then $X_{i,j}$ embeds inside just one interval of $X_{k,l}$. If $i=k$, comparison is exactly by the second index, by nesting and size. The key claim excludes every other comparison. Reindexing $I$ in increasing order therefore gives an order embedding of Rado's order.

Finally let $H_i$ be the countable induced subgraph on the union of all intervals of the family for $i$. If $i\ne k$, choose $j>i$ with $j\ge k$. Then $X_{i,j}$ belongs to the age of $H_i$ but not to that of $H_k$: any finite image in $H_k$ would lie in $X_{k,l}$ for some sufficiently large $l$, contrary to the key claim. This proves the asserted antichain of subages. $\square$

## References and distinction from the nonhereditary problem

* [PZ] M. Pouzet and I. Zaguia, [Hereditary classes of ordered sets of width at most two](https://arxiv.org/pdf/2112.02633v2#page=2), Problem 2 and the following discussion of Rado's example and unbounded signatures.
* [LRZ] V. Lozin, I. Razgon and V. Zamaraev, [Well-quasi-ordering versus clique-width](https://doi.org/10.1016/j.jctb.2017.09.012), J. Combin. Theory Ser. B **130** (2018), 1–18; see also [the earlier version](https://arxiv.org/pdf/1503.00571#page=5), Lemmas 6–10 and Theorem 3.
* [ABDP] U. Abraham, R. Bonnet, M. Džamonja and M. Pouzet, [On the ABK Conjecture, alpha-well Quasi Orders and Dress-Schiffels Product](https://arxiv.org/pdf/2303.11451#page=4), Section 4.
* R. Rado, *Partial well-ordering of sets of vectors*, Mathematika **1** (1954), 89–95.

A separate [nonhereditary example](https://probxiv.com/problems/the-micro-world-of-cographs-2) realizes Rado's order using selected disjoint unions of cycles. Its hereditary closure contains an infinite antichain of cycles. Here the whole hereditary closure is wqo by Section 2.
