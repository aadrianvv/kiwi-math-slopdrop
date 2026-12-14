# Existence of the two exponential orbit-growth limits

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r418.md). This is not peer review or formal verification.

Proposed proof, not externally verified. No other research draft is used as an input.

## 1. Statements

Let $G$ be an oligomorphic permutation group on an infinite set. Write $F_n(G)$ for the number of orbits on ordered injective $n$-tuples and $f_n(G)$ for the number on $n$-element sets; oligomorphicity says these numbers are finite. We prove:

**Theorem A (labelled).** The limit
$$
 \lim_{n\to\infty}\left(\frac{F_n(G)}{n!}\right)^{1/n}
$$
exists in $[0,\infty]$.

**Theorem B (unlabelled).** The limit
$$
 \lim_{n\to\infty} f_n(G)^{1/n}
$$
exists in $[1,\infty]$.

These are the two existence questions in the first bullet under Growth rates in [Cameron, *Counting orbits on subsets and tuples*, Oberwolfach Report 37/2007, pp. 2230–2231](https://publications.mfo.de/bitstream/handle/mfo/3023/OWR_2007_37.pdf?isAllowed=y&sequence=1#page=59). See also the exponential-growth case on [p. 23 of *Aspects of infinite permutation groups*](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/stand.pdf#page=23). The assertions allow infinity, in particular excluding oscillation between a finite lower rate and infinite upper rate. We do not classify all the values, prove ratio convergence, or treat the distinct normalization $(f_n/n!)^{1/n}$.

Here is the idea. A non-totally-indiscernible sequence furnishes a supply of order markers. Define its patch by **persistent** failure of indiscernibility on naming a point. A shuffle of finite configurations between consecutive markers bounds their types over the entire patch exterior, in terms of a global **liminf**. This uses only one extra marker per copy asymptotically, regardless of the arities needed to see changes of type. Intersecting patches need not nest. We compress data from finite connected unions by moving one patch at a time, using a Ramsey argument over the exterior of the receiving patch. On contracting the resulting components the quotient is monadically stable. Finally, decorations of such a quotient cannot increase the relevant upper exponential rate; in the unlabelled case a finite Burnside comparison deals with twisted transports of the decorations.

## 2. Preliminaries

We may work with $G=\operatorname{Aut}(M)$ in countable infinite degree, where $M$ is the canonical structure naming every injective-tuple orbit by a relation. Indeed, for an arbitrary original degree take a countable subset meeting each orbit and realizing every possible one-point orbit extension over every finite tuple it contains. Build it in countably many rounds of adding witnesses. Back-and-forth in the induced canonical language makes equality of orbit labels precisely equality of automorphism orbits on tuples. This preserves both sequences. The structure is homogeneous and $\omega$-categorical. In it equality of complete types of finite tuples over finite parameters means that an automorphism fixing the parameters realizes the match.

Put
$$
 A=\liminf_n(F_n/n!)^{1/n},\qquad B=\liminf_n f_n^{1/n}.
$$
We have $A\le B$ since $F_n\le n! f_n$. For each theorem only its finite-liminf case needs proof; in particular we may assume $A<\infty$ throughout, and assume $B<\infty$ when using bounds in terms of $B$. No implication from finite $A$ to finite $B$ is needed.

We specify the external inputs. A sequence is indiscernible over a parameter set if increasing finite lists of the same length from it have the same type over that set. An indiscernible set has the corresponding invariance under all reorderings. Two sequences are mutually indiscernible if each is indiscernible over all entries of the other.

* **BL:** [Braunfeld–Laskowski, *Indiscernibles in monadically NIP theories*, §2, especially Definitions 2.1, 2.3, 2.11 and Theorem 2.12 with its proof](https://www.math.umd.edu/~laskow/Pubs/Distal.pdf#page=4). For a complete monadically NIP theory we use (i) dp$^+$-minimality: for a $\mathbb Q$-indexed indiscernible sequence and a singleton $y$ there is a cut position $t\in\mathbb R\cup\{\pm\infty\}$ so that the parts strictly before and strictly after it are mutually indiscernible over $y$ and also the term at $t$ if present; (ii) endless indiscernible triviality: for an indiscernible sequence indexed without endpoints, indiscernibility over each singleton of a set implies indiscernibility over the set; (iii) dp-minimality, in particular a singleton cannot break two mutually indiscernible sequences (see also BL §2.1 just before Definition 2.1). For failure of monadic NIP we use the tuple-coding implication invoked in BL Theorem 2.12, proof of (3) implies (1). Monadic NIP, respectively monadic stability, requires NIP, respectively stability, in every unary expansion.
* **BBH:** [Bodor–Braunfeld–Hanson, *Labelled growth rates of $\omega$-categorical structures and applications in choiceless set theory*, §§3.1–3.2](https://arxiv.org/pdf/2509.12656#page=6), in particular Fact 3.3 (Bodor's structural description), Theorem 3.6, Fact 3.17 and Lemmas 3.18–3.19. Their $\ell_n$ is our $F_n$. These inputs classify the monadically stable actions as needed below and give lower bounds and singleton order witnesses in the other cases.

**Reduction to monadic NIP.** Otherwise tuple coding gives fixed-length tuples $a_i,b_j$ and singletons $c_{ij}$ such that a formula on $a_i,b_j,c_{kl}$ holds precisely when $(i,j)=(k,l)$. Finite parameters, if used, are fixed. All finite tables are realized in $M$ by completeness. The following is the counting argument of BBH Lemma 3.19 with tuple anchors instead of singleton anchors. For a given large $n$ take a square table of side $m=\lfloor n/\log n\rfloor$. List first the distinct parameter and anchor entries, in a fixed order, say $d=O(m+1)$ entries. The $m^2$ cell singletons are distinct. Fill the remaining $n-d$ slots injectively from the cells off this list. Each choice gives a distinct orbit by the formula, since the initial entries are fixed position by position. Thus
$$
 F_n\ \ge\ (m^2-n)^{n-d}=n^{(2-o(1))n},
$$
contrary to $A<\infty$.

## 3. Patches and robust cuts

Consider any indiscernible sequence $I=(a_t)_{t\in\mathbb Q}$ of distinct **singletons** in $M$ which is not an indiscernible set. Its **patch** is
$$
 X(I)=\{y\in M:\text{ after deleting any finite set of terms, } I
                 \text{ is still not indiscernible over }y\}.
$$
All such patches are used. They need not be parameter-definable.

**Order test.** There is an increasing list length $r$ and an adjacent transposition of two positions in it which changes the type. Otherwise, on each finite increasing list all adjacent transpositions would be realized by automorphisms, hence so would all permutations. Consequently, with a sufficient fixed number of terms padded on each side of a range of indices, one can read the order on any two distinct terms inside the range from their joint type with the ordered pads. Insert them at the two test positions, taking the preceding positions from the left pads and the following ones from the right pads. This works even when no binary order is definable without parameters, for example with circular order or betweenness. It also proves $I\subseteq X(I)$: for $y=a_t$ vary a second term across $t$ with the same pads before and after both, avoiding any prescribed finite deletions.

**Cut test.** By BL (i), for $y\in X(I)$ its cut $t_y$ has infinite sides. On omitting the possible term at the cut, the type over $y$ of an increasing list of given length depends only on the number of terms to the left of the cut, by mutual indiscernibility. For some length these types are not all equal, by persistence. Thus two adjacent counts give unequal types. For suitable nonnegative integers $u_y,v_y$ this compares lists consisting of $u_y$ terms on the left, **one moving term** on either side, and $v_y$ terms on the right, in increasing order. Any choices respecting this description work. We can use common extreme padding for arbitrarily many comparisons from any fixed finite collection of points.

In the other direction, if $y\notin X(I)$, then deleting at most one term suffices for indiscernibility over $y$. Indeed, omitting just the cut term if present gives a type depending only on the left count. Every feasible count can be realized avoiding any finite deletion set, so these types agree. In particular, for any finite $D\subseteq M\setminus X(I)$ we may delete at most $|D|$ terms so the remaining sequence is indiscernible over $D$, by BL (ii). The remaining order is still dense without endpoints, and the persistent cut tests are unaffected.

## 4. Anchored shuffles

For $S\subseteq M$ and finite $D\subseteq M\setminus S$ write $t_n(S,D)$ and $s_n(S,D)$ for the numbers of $G_D$-orbits meeting, respectively, the injective $n$-tuples in $S$ and the $n$-sets in $S$; $G_D$ fixes $D$ pointwise. It need not preserve $S$.

**Lemma 1.** For any patch $S=X(I)$, all such $D$, and every $n\ge1$,
$$
 \frac{t_n(S,D)}{n!}\le \frac{(n+1)^{n+1}}{n^n} A^{n+1},
 \qquad
 s_n(S,D)\le \frac{(n+1)^{n+1}}{n^n} B^{n+1}.
 \tag{1}
$$
The prefactor is at most $e(n+1)$.

**Proof.** First describe the common construction. Fix $n,D$ and choose a finite list of representatives in $S$ of the desired orbits. Let $h$ be sufficient padding on **each** side for the order test and all the cut tests for all the entries in these representatives. Crucially $h$ need not be uniform in $n$ or $D$, but it is independent of the number $k$ of copies to be used.

Pass to the sequence indiscernible over $D$ from §3. In it choose $h$ ordered left pads, $k+1$ successive markers $m_0<\cdots<m_k$ in index order, and $h$ ordered right pads. For each gap $(m_{i-1},m_i)$ independently select any representative and transport it by an element of $G_D$ as follows. In the source sequence take an increasing list of the same length as the combined pads and markers, with the gap at the prescribed rank straddling **all** the finitely many cut positions of that representative. That is, all source markers through number $i-1$ are strictly on the left of every cut, and all starting with number $i$ strictly on the right. Avoid the entries of the representative. The automorphism taking this list to the fixed list exists by indiscernibility over $D$. Use the image of the representative as the data for gap $i$. We do not require these automorphisms to agree off the specified lists.

For any data element $y'$ consider the sequence of complete types
$$
 \operatorname{tp}(m_j/\text{all ordered pads},y'),\qquad 0\le j\le k .
$$
For data in gap $i$ this sequence has a single change, between $i-1$ and $i$. Indeed the corresponding source types are constant on each side by mutual indiscernibility over the original element, even with the pads fixed. They differ by its cut test, using the needed sublists of the pads. This comparison uses neither $D$ nor the other data elements. In particular data from different gaps are disjoint; they also avoid $D$, pads and markers by construction. No assertion that the new data remain in $S$ is needed.

**Labelled counting.** Write $d=|D|$, $b=d+2h$ and $N=k(n+1)+1+b$. Use the first $b$ positions for $D$ in fixed order and the ordered pads, the next $k+1$ for the markers in arbitrary permutation, and the last $kn$ for the data. Partition the last positions into $k$ ordered blocks of size $n$, reading the positions within each block increasingly for its tuple. The order test recovers the marker permutation from the orbit of the full tuple. The single change just proved recovers the block of each data position. Restrictions with the fixed $D$ recover the chosen tuple orbits. Hence
$$
 F_N\ \ge\ (k+1)!\frac{(kn)!}{(n!)^k}\, t_n(S,D)^k .
 \tag{2}
$$

**Unlabelled counting.** Use sets as the representatives. Consider the resulting $N$-set with just the following marks: the ordered $b$ distinguished points for $D$ and the pads, and the **unordered subset** of $k+1$ markers. The orbit of this marked set determines the ordered list of $k$ chosen set orbits. Indeed any isomorphism of the marks induced by $G$ preserves the ordered pads, so must match the marker sets in their actual index order by the order test. Hence it preserves every gap assignment by the single-change rule. It fixes $D$ pointwise and so matches the data sets gap by gap within their original $G_D$-orbits. There are at most $N^b\binom{N}{k+1}$ markings of a fixed set. This proves
$$
 f_N\ \ge\ \frac{s_n(S,D)^k}{N^b\binom{N}{k+1}} .
 \tag{3}
$$
In particular there is no $(k+1)!$ charge for ordering markers, nor a choice of a separate witness for each data entry in the markings.

In either case estimates on this arithmetic progression give lower bounds for the global lower rate. Indeed $F_{N+j}\ge F_N$ by extension, and $f_N\le\binom{N+j}{j} f_{N+j}$ by extending each set. For bounded $j$ the losses, including the factorial normalization in the first case, are polynomial. With $n,D,h$ fixed let $k\to\infty$; the $k$th root of $\binom{N}{k+1}$ tends to $(n+1)^{n+1}/n^n$ by Stirling, as does that of $N!/((k+1)!(kn)!)$. Taking roots in (2)–(3) yields (1). $\square$

## 5. Intersections and compression

**Lemma 2 (contact).** If $X(I)\cap X(J)\ne\varnothing$ then infinitely many terms of $I$ lie in $X(J)$ or infinitely many terms of $J$ lie in $X(I)$.

**Proof.** Suppose both contacts are finite and take $y$ in the intersection. Build infinitely many rows of four terms, one on each side of the cut for $y$ in each sequence. In each sequence choose the left terms strictly decreasing and the right terms strictly increasing in row number. Avoid the two finite contacts. Every chosen term from one sequence is therefore exterior to the patch of the other sequence. By §3, designate for it at most one exceptional term of the other sequence whose deletion makes that sequence indiscernible over the chosen term.

Colour a pair of rows, earlier and later, by all incidences of these directed designations between the two rows (in either direction, retaining column positions). Pass by Ramsey to an infinite homogeneous subsequence. No inter-row designation remains. An incidence from an earlier to a later row would give multiple distinct targets for one source in the first row; one from a later to an earlier would give multiple targets for a source in the third row.

Use the $I$-terms of the even rows and the $J$-terms of the odd rows in this subsequence, in their respective index orders. Both resulting sequences are endless. Each is indiscernible over every term of the other, since no designated exception is present, hence they are mutually indiscernible by BL (ii). Yet both are broken by $y$ by the cut tests, since infinitely many terms remain on each side. This contradicts BL (iii). $\square$

**Lemma 3 (transfer).** For two meeting patches $S,T$, in at least one direction, say from $S$ to $T$, the following holds:
$$
 \text{for every finite }U\subseteq S,\ D\subseteq M\setminus S
 \text{ finite, there is }g\in G_D\text{ with }gU\subseteq T.
 \tag{4}
$$

**Proof.** By Lemma 2 orient so that $S=X(I)$ and infinitely many terms of $I$ are in $T$. Delete the at most $|D|$ exceptions on $I$ for $D$. From the remaining sequence choose a finite increasing list witnessing every failure of indiscernibility over the individual members of $U$, by taking the union of finitely many witnesses. Let its length be $l$.

On the remaining terms of $I$ in $T$ colour each increasing $j$-list, for $1\le j\le l$, by its complete type over $M\setminus T$. Each colouring is finite. Indeed, any finite family of distinct types could be distinguished by finitely many exterior parameters, whereas (1) bounds its size independently of those parameters. By finitely many applications of Ramsey we get a list of length $l$ homogeneous for each of these colourings. Map the witness list to it by an automorphism fixing $D$, using the remaining indiscernibility. An image of a member of $U$ outside $T$ would distinguish two increasing sublists of the same length over $M\setminus T$, impossible. $\square$

Partition $M$ by the equivalence generated by membership in a common patch, including isolated points as singleton classes. Call the classes **components**. This is a $G$-invariant partition, since the family of patches is invariant.

**Lemma 4 (finite connected compression).** For any nonsingleton component $C$, any finite subset $U\subseteq C$ and finite $D\subseteq M\setminus C$, an element of $G_D$ sends $U$ into a single patch disjoint from $D$.

**Proof.** Cover $U$ by a finite family of patches in $C$ whose intersection graph is connected, by including the finitely many patches of suitable connecting chains. Maintain only that we have a finite connected cover of the current data by patches missing $D$. If more than one remains, choose an adjacent pair and orient it $S\to T$ by (4). Choose one intersection witness for each edge of the cover graph. Transfer all data points and witnesses lying in $S$ into $T$, fixing $D$ and all data points and witnesses outside $S$. Call the automorphism $g$.

Keep $T$, drop $S$, and replace every other patch $P$ by $gP$. The data, now moved by $g$, are covered and all patches still miss $D$. Edges not involving $S,T$ survive by transport. For a neighbour $P$ of $S$ other than $T$, the moved witness lies in $gP\cap T$. For a neighbour of $T$ other than $S$, the witness either stays or moves into $T$, again preserving adjacency. Thus the new graph is connected, even if some patches coincide. Iterating proves the lemma. $\square$

Write $t_n(C),s_n(C)$ for the numbers of local types of injective tuples, respectively sets, in a component $C$ over its whole exterior. Here two objects have the same type if for **each finite** $D\subseteq M\setminus C$ some element of $G_D$ matches them. This is an equivalence relation; we do not need a simultaneous match fixing the whole exterior. For nonsingleton $C$,
$$
 \frac{t_n(C)}{n!}\le e(n+1) A^{n+1},\qquad
 s_n(C)\le e(n+1) B^{n+1}.
 \tag{5}
$$
Indeed take any finite number of distinct local types, choose one representative each and distinguish them by a common finite exterior $D$. Compress **all representatives at once** by Lemma 4, retaining distinctness over $D$. Then (1) applies, since the receiving patch misses $D$. For a singleton the counts are one at $n=1$, zero above.

## 6. The quotient

Let $Q$ be the closure of the permutation group induced by $G$ on the components. It is oligomorphic, and closure does not change any finite tuple orbits. If the quotient is infinite then $F_n(Q)\le F_n(G)$ by representative lifting. In particular its lower labelled rate is finite.

**Lemma 5.** If the quotient is infinite its canonical structure is monadically stable.

**Proof.** By BBH Fact 3.17 the quotient is NIP. If unstable, by BBH Lemma 3.18 there are singletons in the quotient in an infinite sequence ordered by a formula on pairs with finitely many parameters. Lift the parameters to a fixed real tuple $b$ and the ordered points to real representatives. The comparison on real representatives with these parameters is invariant under $G_b$ and therefore definable over $b$: there are finitely many such orbits on pairs and they are defined by the canonical relations with $b$. The same applies to the component equivalence without parameters.

By Ramsey and compactness take a $\mathbb Q$-indexed sequence $I$ of representatives of **distinct** components indiscernible over $b$ and ordered by this comparison. More explicitly, require strict comparison in index order, distinct components and indiscernibility over $b$ for all finite lists. Each finite requirement is realized by thinning the original sequence. A countable model with the resulting data may be identified with $M$ by $\omega$-categoricity, matching $b$ by its type. The sequence must be an indiscernible set over the empty set: otherwise it is contained in its own patch by §3, impossible.

We recall why the hidden parameter order on such a set contradicts the growth bound. On $m$ chosen terms we can independently prescribe $m$ arbitrary orders using $m$ images of $b$, since every permutation of those terms is induced by an element of $G$. Appending these images to the list gives at least $(m!)^m$ orbits of tuples with repetitions of length $q=m(1+|b|)$, distinguished by the comparison tables. Their number is at most $q^q F_q(G)$, by recording the equality pattern and the injective tuple of first occurrences. This forces $A=\infty$ by Stirling and bounded-gap interpolation as in §4. Thus the quotient is stable. BBH Lemma 3.19 now gives monadic stability, since the other stable case would again have infinite lower labelled rate. $\square$

## 7. Labelled assembly

We prove Theorem A. Let $u_j$ be the maximum $t_j(C)$ over components and put
$$
 U(z)=\sum_{j\ge1} u_j z^j/j!.
$$
By (5) this converges for $0\le z<1/A$, taking $1/0=\infty$. Put $F_0(Q)=1$, and take counts above the degree to be zero for finite $Q$. By Lemma 5 and BBH Theorem 3.6, $\sum_{k\ge0} F_k(Q)w^k/k!$ is entire, including the finite case.

We have the coefficientwise majorization
$$
 \sum_{n\ge0} F_n(G)z^n/n!
 \ \preceq\ \sum_{k\ge0} F_k(Q)\, U(z)^k/k!,
 \qquad F_0(G)=1.
 \tag{6}
$$
Indeed partition the tuple positions according to their components. For $k$ parts, order them canonically, say by least position. There are $F_k(Q)$ choices for the orbit of their component list. Move the components to fixed representatives and record local types of the subtuples, in position order. Agreement of all these local types suffices: match one part at a time fixing all other current data, which are finite and outside the component being handled. The factor $1/k!$ in (6) removes the ordering used in the power $U^k$ to count partitions. No independent lifts of full component automorphisms are assumed.

The right hand side converges at every indicated $z$, so $\limsup_n (F_n(G)/n!)^{1/n}\le A$, as required.

## 8. Unlabelled assembly

For Theorem B assume $B<\infty$. Let $v_j=\max_C s_j(C)$. By (5) the ordinary series $V(z)=\sum_{j\ge1} v_j z^j$ converges for $0\le z<1/B\le1$. Consider finite sets of components decorated by a choice at each occupied component of a positive size $j$ and a colour from a fixed palette of size $v_j$, acted on by $Q$ without changing colours. Weight is the sum of sizes.

**Twisting comparison.** The number of orbits of such decorations of weight $n$ bounds $f_n(G)$ from above. To see this, first fix a $Q$-orbit of finite occupied component sets with their positive sizes, and choose one representative. The actual image of $G$ realizes all required moves by density on finite lists. With this representative fixed, each component $C$ of size-mark $j$ has its own finite palette of local $j$-set types. The setwise stabilizer in $G$ of the representative, preserving the sizes, acts on the product of these palettes by permuting components and transporting their types. This is well-defined since $g$ transports the entire exterior equivalence for $C$ to the one for $gC$. A single orbit of local decorations gives at most one global set orbit: after transport use the same successive exterior-fixing matches as in §7.

Take the finite image on the occupied components and their local palettes together. For any group element and a cycle of its component permutation, all sizes on the cycle are some common $j$. A fixed local decoration has at most $v_j$ choices along that cycle, as the first colour determines all others and need not return consistently. With ordinary untwisted palettes the count is exactly $v_j$ per cycle. Burnside averaging over the same finite group bounds the former orbit count by the latter. The latter uses the entire induced component permutation group of the $Q$-stabilizer by density. Summing proves the comparison. In particular no globally consistent numbering of local types has been tacitly assumed.

**Convergence for ordinary decorations.** By BBH Fact 3.3, citing Bodor, the monadically stable quotient action is obtained from finite-domain permutation groups by finitely many finite direct products on disjoint unions, wreath products with the infinite symmetric group acting on the copies, and passages to closed supergroups. For these actions the ordinary orbit series of decorations (including the empty decoration) converges at every $0\le z<1/B$. This holds in finite degree $d$ by the majorant $(1+V(z))^d$. Direct products multiply the series and supergroups only decrease the coefficients. In the wreath step, if the previous series is $1+\sum_{n\ge1}d_n z^n$, the new one is
$$
 \prod_{n\ge1}(1-z^n)^{-d_n},
$$
since the nonempty decorated copy types form a multiset. Its logarithm is at most $\sum_{n\ge1}d_n z^n/(1-z)$ for $0\le z<1/B\le1$, so induction applies.

The comparison now gives convergence of $\sum f_n(G)z^n$ throughout the same interval. Hence $\limsup_n f_n(G)^{1/n}\le B$, completing the proof. $\square$
