# Robust asymmetry and exact minimum relabeling distance of random Steiner systems

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

Fix integers $k>t\ge2$. Let $v$ tend to infinity through admissible orders (the divisibility conditions $\binom{k-i}{t-i}\mid\binom{v-i}{t-i}$ for $0\le i<t$). Choose a uniformly random labelled Steiner $t$-$(v,k,1)$ system $\mathcal B$ on $[v]$. Let
\[
 M=|\mathcal B|=\binom vt/\binom kt,\quad
 r_1=\binom{v-1}{t-1}/\binom{k-1}{t-1},\quad
 r_2=\binom{v-2}{t-2}/\binom{k-2}{t-2}.
\]
For a permutation $\pi$, write $S_\pi=\{x:\pi x\ne x\}$, $H_\pi=|\{A\in\mathcal B:A\cap S_\pi\ne\varnothing\}|$, and $d_\pi=|\mathcal B\setminus\pi(\mathcal B)|$ (half the symmetric difference).

**Theorem.** With probability $1-\exp(-\Omega_{k,t}(M))$, simultaneously for every permutation $\pi$,
\[
 (1-O_{k,t}((\log v)^{-1/2}))\,H_\pi\ \le\ d_\pi\ \le H_\pi.
\tag{1}
\]
On this event, for all sufficiently large admissible $v$ the minimum of $d_\pi$ over $\pi\ne1$ is exactly $2(r_1-r_2)$, and precisely the transpositions attain it. Thus the orbit of a typical system under relabeling has minimum block-deletion distance exactly the obvious transposition distance, and (1) controls all support sizes, not just exact automorphisms.

**Relation to the old question and prior.** [Cameron’s 2014 discussion of Steiner systems](https://cameroncounts.wordpress.com/2014/03/05/steiner-systems/) asks about asymmetry beyond triples. Plain asymmetry for triples is classical by Babai (1980) and [Cameron’s independently circulating argument, arXiv:1507.02190 §3](https://arxiv.org/pdf/1507.02190#page=3). In the general fixed-parameter setting, plain asymmetry also follows by combining their orbit-compression strategy with [Keevash, *Counting designs*, Theorem 6.1](https://people.maths.ox.ac.uk/keevash/papers/count-designs-final.pdf#page=21); it is not the new claim. Here the compression handles partial agreement, even when $\pi$ keeps no complete nontrivial orbit inside the system. [Forbes–Grannell–Griggs](https://grannell.net/Papers/FRACISO.pdf#page=1) study a different distance between isomorphism classes of triple systems, minimizing over alignments and allowing trades; that distance is zero on two labellings of the same system. Targeted searches for robust asymmetry, minimum distance under relabeling and approximate automorphisms of Steiner systems did not locate (1) or the exact minimum. This is not an exhaustive priority statement.

## 1. Counting a large partially preserved orbit segment

Put $N=\binom vk$. Keevash’s cited enumeration theorem with multiplicity $1$ gives
\[
 \log \#\{\text{labelled Steiner }t\text{-}(v,k,1)\text{ systems}\}
 =M\big((k-t)\log v+O_{k,t}(1)\big).
\tag{2}
\]
Indeed the factor inside the $M$-th power in that theorem is a fixed positive constant times $\binom{v-t}{k-t}$, times $1+o(1)$. We use only the lower bound from (2).

Fix $\pi$. Among chosen blocks count the directed, nonloop arrows $A\to\pi A$ for which both endpoints are blocks. Denote their number by $R_\pi$. In the action on all $k$-sets, each set is the origin of at most one such arrow and the target of at most one. Greedily retaining any arrow and deleting all those incident to either of its endpoints deletes at most three arrows at that step (the chosen arrow is counted at both endpoints); a 2-cycle deletes at most two. Thus if $R_\pi\ge3q$, there are $q$ arrows with pairwise disjoint endpoints. Choose the first $q$ arrows of the greedy procedure in a fixed lexicographic edge order; this makes the code deterministic.

Encode $\mathcal B$ by the set $\mathcal A$ of its $M-q$ blocks left after deleting just the $q$ chosen targets, and the subset $P\subseteq\mathcal A$ of the $q$ chosen origins. Endpoint disjointness guarantees that all origins remain in $\mathcal A$. The decoder recovers $\mathcal B=\mathcal A\cup\pi(P)$, proving injectivity. Consequently the number of systems with $R_\pi\ge3q$ is at most
\[
 \binom{N}{M-q}\binom{M-q}{q}
 \le 2^M\exp\big((M-q)((k-t)\log v+C_{k,t})\big)
\tag{3}
\]
when $q\le M/4$, by $\binom{N}{u}\le(eN/u)^u$ and $N/M=O_{k,t}(v^{k-t})$.

Take $q=\lfloor A_{k,t} M/\log v\rfloor$ with a fixed sufficiently large constant. From (2) and (3) the probability for a fixed $\pi$ is $\exp(-\Omega_{k,t}(M))$, with exponent made at most $-2M$ by choosing $A_{k,t}$ sufficiently large. Union over $v!$ possible permutations costs $\log(v!)=o(M)$ since $t\ge2$. Thus, with the probability claimed, we may assume simultaneously
\[
 R_\pi=O_{k,t}(M/\log v)\qquad\text{for every }\pi.
\tag{4}
\]

## 2. From partial agreement to relative edit distance

For any $\pi$ all blocks disjoint from $S_\pi$ are preserved. The preserved blocks meeting $S_\pi$ are either counted by $R_\pi$ or setwise fixed by $\pi$. If a setwise fixed block contains a moved point $x$, it contains $\pi x\ne x$ too, hence there are at most $s r_2$ such blocks for $s=|S_\pi|$. Since $H_\pi\ge s r_1/k=sM/v$, if $s\ge v/\sqrt{\log v}$ the fraction of preserved touched blocks is at most
\[
 \frac{s r_2+R_\pi}{H_\pi}
 \ \le\ \frac{k(k-1)}{v-1}+O_{k,t}\!\left(\frac{v}{s\log v}\right)
 = O_{k,t}((\log v)^{-1/2})
\tag{5}
\]
using $r_2/r_1=(k-1)/(v-1)$.

For $0<s< v/\sqrt{\log v}$ a deterministic argument suffices. A block with exactly one moved point is mapped to a different $k$-set sharing its $k-1\ge t$ fixed points, which cannot itself be a block by Steiner uniqueness. Thus each preserved touched block contains at least two moved points, and their number is at most $\binom{s}{2}r_2$. Dividing by $H_\pi\ge s r_1/k$ makes the fraction at most $k(s-1)(k-1)/(2(v-1))=O_k((\log v)^{-1/2})$. Together with (5) this proves (1), with the identity immediate.

## 3. Exact nearest other labelling

A transposition changes precisely the blocks containing exactly one of its two points, so its distance is exactly $2(r_1-r_2)$. A permutation with $3\le s<3k$ has
\[
 d_\pi\ \ge\ H_\pi-\binom{s}{2}r_2
 \ \ge\ s r_1-2\binom{s}{2}r_2
 \ >\ 2(r_1-r_2)
\]
for sufficiently large $v$, using the first two terms of the union bound for the $s$ families of blocks containing each moved point (Bonferroni), and $r_2/r_1\to0$. When $s\ge3k$, $H_\pi\ge3r_1$ and (1) gives $d_\pi>2r_1$. These cases exhaust the nonidentity permutations; the only permutations with $s=2$ are transpositions. The same overwhelming proportion holds if one chooses unlabelled systems uniformly: passage from labelled to unlabelled classes multiplies the exceptional proportion by at most $v!$, still negligible at the scale of (4).
