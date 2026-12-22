# Completing partial inversive planes with exceptional derived structures

Let \(q\ge2\). A partial inversive plane of order \(q\) is a \(3\)-\((q^2+1,q+1,\le1)\) design: its \((q+1)\)-subsets are circles and each triple lies in at most one circle. Derive at \(x\) by deleting \(x\) from all circles through it. This produces a partial affine plane on \(q^2\) points. Its deficit \(e_x\) is \(q^2+q\) minus its number of lines.

**Theorem.** Let \(B\) be a set of \(b\) exceptional points, and let \(G\) be its complement. Suppose \(0\le b\le q\) and
\[
 b(b-1)(b-2)<(q+1)(q+1-b).
 \tag{1}
\]
Suppose only for every \(x\in G\) that the derived structure at \(x\) admits an affine-plane completion. Assume also \(e_x+e_y+b\le q+1\) for distinct \(x,y\in G\). Then the partial inversive plane admits a unique completion. There is no assumption on the deficits or affine extendibility at the exceptional points. A sufficient uniform condition on the good deficits is \(2\max_{x\in G}e_x+b\le q+1\).

In particular for any fixed \(0<c,c'<1\) and sufficiently large \(q\), one may have up to \(c' q^{2/3}\) exceptional points with arbitrary deficits, provided each other point has \(e_x\le c q^{2/3}\). This uses the companion two-thirds-deficit affine completion [proof](../s0218-affine-plane-automatic-parallelism/PROOF.md), and both (1) and \((2c+c')q^{2/3}\le q+1\) hold for large \(q\). The theorem itself is a compatibility and repair result and does not strengthen the two-thirds threshold for an individual arbitrary affine plane.

**Comparison.** [Grace–Metsch–Van de Voorde, Theorem 8 and Corollary 2](https://arxiv.org/html/2505.23995v2#S3.Thmtheorem8) first verify completion of the derived structure at every point under sufficient hypotheses before gluing. The [pair-rank gluing companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/extremal/affine-plane-inversive-gluing.md) also assumes every derived structure is completable. We use its compatibility argument only on good vertices, then recover exact pair multiplicities globally and repair the bad derived structures. The sharpness example for the separate local-only repair is a variation on the classical Baer construction, cf. [Grace–Metsch–Van de Voorde, Example 1](https://arxiv.org/html/2505.23995v2#S2.Exexample1).

## 1. Compatibility at the good points

Choose one affine completion at each \(x\in G\). If \(L\) is one of its added lines, call \(C=L\cup\{x\}\) a candidate at \(x\). Each such \(L\) has at least \(q-e_x+1\) points on no other added line, since any other added line meets it at most once. If \(z\) is one of these points and is good, the missing triples containing \(x,z\) have third points precisely \(C\setminus\{x,z\}\). The original derived structure at \(z\) therefore lacks exactly one line through \(x\), and its chosen completion adds \(C\setminus\{z\}\), so \(C\) is also a candidate at \(z\).

Let \(S\) consist of \(x\) and these simple good points of \(L\). Thus \(|S|\ge q-e_x+2-b\). We show \(C\) is a candidate at each \(y\in C\cap G\setminus S\). Here \(|S|>e_y\) by hypothesis. All triples consisting of \(y\) and two points of \(S\) are missing because \(C\) is a candidate at each point of \(S\). In the affine completion at \(y\) every pair from \(S\) thus lies on an added line. Also \(e_y\ge1\): a triple with \(x,y\) and any third point of \(C\) is missing because \(C\) is a candidate at \(x\). In particular \(|S|\ge2\). If no added line at \(y\) contained \(S\), each point of \(S\) would lie on at least two added lines (a point on just one would have to be joined by that line to all others of \(S\)). Its point-line incidence matrix against the added lines has row Gram matrix the all-ones matrix plus a positive diagonal, hence rank \(|S|>e_y\), impossible. So an added line \(D\) at \(y\) contains \(S\). Any \(w\in C\setminus(\{y\}\cup D)\) would be joined in the completion at \(y\) to each point of \(S\) by added lines, since \(C\) is a candidate at the latter points. These lines would all differ: two points of \(S\) already lie together on \(D\), which does not contain \(w\). That would again need more than \(e_y\) added lines. It follows that \(D=C\setminus\{y\}\).

Add to the original circles the union, with duplicates suppressed, of all candidates at good points. This produces a family \(\mathcal C^*\) of \((q+1)\)-subsets. It need not yet be a partial design on triples entirely inside \(B\). But at every good point the induced lines are exactly its chosen completion, by compatibility. Thus **each triple with a good point is covered exactly once**.

## 2. Exact pair multiplicities from the global count

Write \(r_{yz}\) for the number of circles of \(\mathcal C^*\) containing a given pair and \(m_{yzw}\) for the multiplicity of a triple. If the pair has a good endpoint then \(r_{yz}=q+1\), by exact triple coverage through it. For a bad pair \(y,z\), put \(d_{yz}=r_{yz}-(q+1)\). Because there are \(q^2-1\) possible third points and every circle on the pair has \(q-1\) others,
\[
 (q-1)d_{yz}
   =\sum_{w\in B\setminus\{y,z\}}(m_{yzw}-1)\ \ge -(b-2)>-(q-1)
\]
using \(b\le q\). Hence \(d_{yz}\ge0\). The good traces of the circles through a bad pair are disjoint by exact good triple coverage, and each has size at least \(q+1-b\). Thus
\[
 r_{yz}\le \frac{q^2+1-b}{q+1-b},\qquad
 d_{yz}\le \frac{q(b-2)}{q+1-b}.
\]
There are no bad pairs when \(b<2\). Otherwise counting pair incidences over \(\mathcal C^*\) gives
\[
 \sum_{\{y,z\}\subseteq B}d_{yz}
   =\binom{q+1}{2}\big(|\mathcal C^*|-q(q^2+1)\big)
   \le \frac{q b(b-1)(b-2)}{2(q+1-b)}.
\]
By (1) this nonnegative multiple of \(\binom{q+1}{2}\) is strictly smaller than that binomial coefficient, so it is zero. In particular every pair lies in exactly \(q+1\) circles, although exact coverage of bad triples has not yet been proved.

## 3. Exact degrees force the repair; uniqueness

Here is the degree-based repair lemma. Suppose a family of distinct \(q\)-subsets on \(q^2\) points covers all pairs having an endpoint outside \(E\) exactly once, with \(|E|=s<q\). If every point lies on exactly \(q+1\) lines, the family is an affine plane.

If \(L\) is an all-good line, every point \(w\notin L\) has its \(q\) distinct joins to the \(q\) points of \(L\); a line through \(w\) cannot meet \(L\) twice, since such a pair is good and already covered. The degree equation gives exactly one remaining line through \(w\), disjoint from \(L\). Thus the family of lines equal to or disjoint from \(L\) partitions all the points into \(q\) lines, a full class.

Any all-good line outside a given class meets each of its \(q\) members once: no intersection can contain two points of an all-good line, and the members partition all \(q\) points of that line. Therefore distinct classes generated by all-good centers share no member. Indeed a good center of one class is outside the other (if it belonged to both, both would be its equal-or-disjoint family), so it must meet each member of the other class. A shared member would instead be disjoint from that center.

Take all the distinct classes so generated. Each contributes degree one per point. If their number is \(q+1-d\), the remaining lines have degree \(d\) at each point, so there are \(dq\) of them. None is all good, since otherwise it generates a class in the list. But \(E\) has only \(sd<qd\) incidences with them if \(d>0\). Thus \(d=0\): the whole family is partitioned into \(q+1\) full classes. We have not assumed their orthogonality.

It remains to show that no bad pair \(y,z\) lies on two or more lines. Suppose it lies on \(k\ge2\) shared lines, in \(k\) different classes. Count the good points \(w\) by their unique joins to \(y\) and to \(z\). At most \(k(q-2)\) are on a shared line. For every other \(w\), its two joins are in different classes (lines within a class are disjoint), neither one of the \(k\) shared classes. For an ordered pair of different classes among the remaining \(q+1-k\), the two joins are prescribed lines (the member through \(y\) in the first, the member through \(z\) in the second). They can share at most one good point, since two good points would otherwise lie together on two distinct lines. Thus
\[
 q^2-s\ \le\ k(q-2)+(q+1-k)(q-k)
 \ \le\ (q+1)(q-2)=q^2-q-2 .
\]
The second inequality follows by convexity in \(k\) on \([2,q+1]\), with the same value at both endpoints. This contradicts \(s<q\). So every pair occurs at most once, and the exact degrees force every pair to occur once. This proves the degree-based repair lemma.

For a bad vertex \(y\) derive \(\mathcal C^*\) at \(y\). It is a family of distinct \(q\)-sets on \(q^2\) points. Every pair involving a good point is covered exactly once by §1, and all point degrees are exactly \(q+1\) by §2. The exceptional set is \(B\setminus\{y\}\), of size \(s=b-1<q\). The degree-based lemma shows that this derived structure is an affine plane as well. Thus every triple of the original point set is covered exactly once by \(\mathcal C^*\).

Finally the chosen completion at any good point is unique. First note \(e_x\le q\): for \(b\ge1\) this follows from the good-pair hypothesis, since there are at least two good points. For \(b=0\), the same hypothesis could allow \(e_x=q+1\) only if every other deficit were zero, which is impossible: any missing triple at \(x\) gives a positive deficit at each of its other points. In an affine completion with at most \(q\) added lines, each added line has a point on no other added line; its original unjoined neighbors force that missing line through that point in every completion. Since \(b\le q\), every circle in any global completion has a good point. Its membership is therefore forced by the corresponding unique local completion. This proves global uniqueness. \(\square\)

## 4. A local-only repair threshold and sharpness

**Local-only repair lemma.** Let \(\mathcal L\) be a family of distinct \(q\)-subsets of a set \(V\) of \(q^2\) points. Suppose that every pair with at least one endpoint outside \(E\subseteq V\) is covered exactly once. Impose no condition on pairs entirely in \(E\). If \(s=|E|\) satisfies \(s^2<q\), then \(\mathcal L\) is an affine plane.

For \(s=0,1\) every pair is already covered exactly once, and the conclusion follows from the affine plane axioms by the degree count below. For \(s\ge2\), write \(m_{uv}\) for the multiplicity of the pair \(u,v\) and \(r_u\) for the number of lines through \(u\). Every good \(u\) has \(r_u=q+1\). For any exceptional \(u\),
\[
 (q-1)(r_u-q-1)=\sum_{v\in E\setminus\{u\}}(m_{uv}-1)\ \ge -(s-1)>-(q-1).
\]
Thus \(r_u\ge q+1\). The good traces of the lines through \(u\) are pairwise disjoint (each pair \(u,w\) for \(w\notin E\) is covered exactly once) and each has size at least \(q-s\). Hence \(r_u\le(q^2-s)/(q-s)\) and
\[
 0\le \sum_{u\in E}(r_u-q-1)\le \frac{s q(s-1)}{q-s}<q,
\]
where the last inequality is exactly \(s^2<q\). This integer sum is \(q(|\mathcal L|-(q^2+q))\) by counting all incidences. It is therefore zero, so all degrees are exactly \(q+1\). Apply the degree-based repair lemma from §3, since \(s<q\).

**Sharpness of the repair lemma.** Let \(q=s^2\) with \(s\ge2\) a prime power. In \(\mathrm{PG}(2,q)\) take the Baer subplane \(\mathrm{PG}(2,s)\), using the subfield. A line not extended from the subplane meets it in one point, while an extended subplane line meets it in \(s+1\) points. This follows by viewing a nonzero homogeneous line equation over \(\mathbb F_q\) as one or two independent linear equations over \(\mathbb F_s\). The external parts of extended subplane lines are disjoint (two such lines meet in the subplane); their total size is \((q+s+1)(q-s)=q^2-s\), hence they partition the points outside the subplane. Regard those external points as good and adjoin \(s\) new bad points \(E\). For each nonextended line retain its \(q\) good points as a line. To the good trace of each extended line adjoin *all* \(s\) bad points, giving size \(q\) again. Pairs of good points retain their unique projective line, and every good-bad pair lies once because the extended traces partition the good points. But each bad-bad pair lies on \(q+s+1\) lines. This is a sharp example for the abstract repair lemma, not a counterexample to global inversive completion.

