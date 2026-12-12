# Zenodo comparison for seven entries matched to records created before 2 December 2026 (12 December 2026)

**What was compared.** Seven entries that `review/ZENODO-OVERLAPS.md` matched, from titles and
abstracts only, to Zenodo records of Zixuan He created on 30 November or 1 December 2026. For
each, the entry's theorem (from its proof file) was put side by side with the theorems of the
record's PDF. The owner's rule for work public before 2 December 2026: an entry that adds nothing
to the earlier work is removed; an entry with something genuinely not in the earlier work is kept,
narrowed to that part, with the earlier work credited and a lower rank.

**How.** Record metadata from `https://zenodo.org/api/records/<id>` (`created` is the server
creation time, UTC); `https://zenodo.org/api/records/<id>/versions` was queried for each record
and every record has exactly one version (`metadata.version` 1.0). All PDFs were downloaded on
12 December 2026 into a scratch directory outside the repository and converted with `pdftotext`;
none failed. One further record found by the local search (24700781, for Wave 32.5) was
downloaded the same way. The local copy of all 7,297 titles and abstracts by this author was
searched with case-insensitive regular expressions on title + abstract (all patterns must match);
the queries are listed per entry. The source questions were opened where the comparison depended
on their wording (Burcroff–Defant arXiv:1907.09451v2 §7 for Wave 54.2). This is a comparison of
statements and methods; correctness of the kept entries is reviewed separately in their reports.

**Outcome words.** `SAME-OR-WEAKER`: everything the entry proves is in the record → recommend
REMOVE. `ENTRY-HAS-MORE`: the record covers part of the entry → KEEP, narrowed. `DIFFERENT`: the
record is about another statement → KEEP.

**Reference times.** The relevant records predate the 2 December 2026 screening cutoff. The individual record-creation dates are given below. They do not establish when this repository's results were drafted.

---

## 1. Wave 52.4 (rank 182) · record 24669976

**Statement.** Entry: for a connected simple graph of cycle rank two whose cycles intersect, with
arbitrary attached trees, the local multiset dimension is 1 if bipartite, 2 for a nonbipartite
figure-eight core; for a nonbipartite theta core with branch lengths $a\le b\le c$ the **bare**
core has dimension 3 exactly when ($a=b$ and $c-a$ odd) or $b=c=a+1$, and 2 otherwise; attaching
trees never increases it; with attachments, two landmarks exist iff some pair of distinct core
roots $r,s$, not rejected by a doubly-flat core edge, admits $\delta\in[-H_r,H_s]$,
$\delta\equiv d(r,s)\pmod 2$, $\delta\notin F_{rs}$ (an $O(n+|C|^3)$ test).
Record, Theorem 1: the same three-way classification (1 bipartite; 2 nonbipartite figure eight;
nonbipartite theta: 2 iff some pair of distinct core roots passes the test (2)–(3), else 3), with
the same rejection rule and the same forbidden-shift set $F_{p,q}$, and the admissible shifts
$-H_q\le j\le H_p$ with "$|j|\le D$ or $j+D$ even". The two parity formulations are equivalent:
for $|j|\le D$ an odd-length geodesic has its middle edge on the core, and the record's $F_{p,q}$
already forbids exactly those shifts, while the entry imposes the parity globally. Appendix A of
the record gives three core landmarks for every nonbipartite theta. Theorem 2–3 of the record
(signed realization for Farhan–Klavžar–Kuziak–Yero Problem 22) are not in the entry.

What the record does **not** contain: any closed-form description of which bare theta cores
$(a,b,c)$ have dimension 3. It treats bare thetas only through the pair test (with all heights 0,
where $j=0$ is always admissible) and cites the single bare value 3 for $(1,2,2)$ from
Simanjuntak–Hasan–Anggarawan (arXiv:2507.15071). The entry's arithmetic classification
"3 iff $a=b$, $c-a$ odd, or $b=c=a+1$", proved for all lengths (explicit two-landmark witnesses
plus a Presburger/SMT lower-bound check over the two exceptional families), is not an immediate
restatement of the record's test: turning the test into an arithmetic condition on $(a,b,c)$ for
unbounded lengths is the content of the entry's "Bare theta classification" section. The entry's
"attaching trees never increases the dimension" is an immediate corollary of the record's test
(a bare pair passing with $j=0$ still passes) and its Appendix A.

**Outcome.** ENTRY-HAS-MORE. In the record: the full Theorem (figure eights, bipartite case, the
height/shift criterion for theta cores with attachments, the three-landmark upper bound). Only in
the entry: the closed-form classification of bare nonbipartite theta cores by $(a,b,c)$.

**Method.** Same for the shared part (core reduction by leaf deletion, distances through the root
of an attached tree, coordinatewise vs swapped equality on core edges, the middle-edge collision
on bridges; for figure eights the same two neighbours of the common vertex). The upper bound for
theta cores differs (record: three landmarks at positions 0, 1, 3 or $u,v,z$ with five tabulated
small cores; entry: two- or three-landmark witnesses checked by Presburger queries).

**Timestamps.** Record created 2026-11-30 05:59:06 UTC (version 1.0, only version), **before**
2 December 2026 and before the first commit.

**Queries.** `multiset (metric )?dimension|unordered distance|Alfarisi` (2 hits: 24669976;
24669990, outer multiset dimension of lexicographic products and joins, unrelated); `bicyclic`
(24669976; 25036879 unrelated); `local multiset` (0 further).

**Proposed catalog lines.**
- credit_and_scope_notes: `Alfarisi et al. 2023 Problem 3.1 / Farhan et al. 2026 Problem 17 (intersecting-cycle bicyclic graphs with attached trees) is answered in He, Zenodo 10.5281/zenodo.24669976 (created 30 Nov 2026), Theorem 1: values 1 and 2 for bipartite graphs and figure eights, and an exact pair test on core distances and tree heights for theta cores. Specific here: the closed-form classification of bare nonbipartite theta cores by their branch lengths.`
- scope_summary: `Closed-form local multiset dimension of bare theta graphs: for a nonbipartite theta with branch lengths a <= b <= c the value is 3 exactly when a=b and c-a is odd, or b=c=a+1, and 2 otherwise. The full answer to the bicyclic question (figure eights, attached trees, the height test) is in He, Zenodo 10.5281/zenodo.24669976 (30 Nov 2026).`

**Proposed new title.** `Closed-form local multiset dimension of bare theta graphs` (the current
title claims the whole intersecting-cycle classification, which is in the record).

**Rank.** Move well down (suggest near the bottom of the externally-posed band, e.g. below
rank 240): the source question is answered in the record; what remains is an explicit corollary-
level classification for the bare core.

## 2. Wave 54.7 (rank 183) · record 24700487

**Statement.** Entry, Theorem: for $d\mid n$, $L=n/d$, the number of flattened Stirling
permutations of order $n$ with $d$ maximal runs, all of length $2L$ (the length-consistent reading
of Buck et al. Open Problem 3), is $\prod_{q=1}^{d-1}\bigl(\binom{(q+1)L-1}{L-1}-1\bigr)$; more
generally, for any composition $(L_1,\dots,L_d)$ of $n$ the count with run profile
$(2L_1,\dots,2L_d)$ is $\prod_{j<d}\bigl(\binom{R_j+L_j-1}{L_j-1}-1\bigr)$, $R_j=\sum_{i>j}L_i$;
the even two-run formula of arXiv:2306.13034v1 Prop. 4.6 omits the $-1$. Record: Theorem 1 gives,
for every positive composition $(s_1,\dots,s_d)$ of $n$ and $m_i=s_i+\dots+s_d$, the count
$\prod_{i=1}^{d-1}\bigl(\binom{m_i-1}{s_i-1}-1\bigr)$ for profile $(2s_1,\dots,2s_d)$; the
"Answer to Open Problem 3" is $\prod_{j=2}^{d}\bigl(\binom{j\ell-1}{\ell-1}-1\bigr)$, $\ell=n/d$,
with the remark that the printed length $n/d$ gives zero; the last paragraph makes the same
correction of v1 Prop. 4.6 (extra word = the globally weakly increasing one). Since
$m_j=R_j+L_j$ and $j=q+1$, both displayed formulas coincide with the entry's on the full
parameter range. **The question "even run lengths" vs "equal run lengths":** in Open Problem 3
$d\mid n$, so the common length $2n/d$ is always even; the record's even-profile theorem contains
the equal-length case, exactly as the entry's own reduction does.

The only item of the entry not in the record is the paragraph "Recurrence for arbitrary prescribed
lengths": a weighted dynamic program over (remaining labels, run index, current length, first-block
flag) on Shankar's colored-block bijection, which counts any profile, including odd run lengths
(e.g. equal runs when $d\mid 2n$, $d\nmid n$). The entry itself says "That is not counted
separately"; it gives no closed form or structural statement for odd profiles, only a
polynomial-time recursion that follows directly from the cited bijection. I do not count it as a
result that would keep the entry.

**Outcome.** SAME-OR-WEAKER → recommend **REMOVE**. (Judgement call recorded for the coordinator:
the odd-profile recursion is not in the record, but it is a routine transfer recursion that the
entry explicitly disclaims as a counted result.)

**Method.** Same reduction (no label pair straddles an even boundary, so contract doubled letters
to an ordinary flattened permutation) and same factor-per-run count (choose the run's label set;
exclude the single choice that would merge it with the next run). Record argues via prefix parity
$b=2C_b+S_b$; entry via Shankar's block form $P^{(2)}bI^{(2)}b$.

**Timestamps.** Record created 2026-12-01 00:51:12 UTC (version 1.0, only version), before
2 December 2026.

**Queries.** `flattened|Stirling permutation` (13 hits; relevant: 24700487; 24808485, 24668316,
24665803 are other flattened-permutation questions, 25068028 mesa sets, others unrelated).

**Proposed catalog lines.** None (removal).

## 3. Wave 56.2 (rank 242) · record 24668530

**Statement.** Entry: for $w\in S_n$ and an integer filling $T=(t_{xy})$ indexed by the inverse
inversions of $w$ (Rothe diagram cells), a row-by-row scan of an active label list, with budgets
$b_x$ and a greedy cross/elbow decision at each tile, accepts iff $T$ is the (southerly) tableau of
a reduced pipe dream of $w$, in $O(n^2)$ time; on acceptance it returns the unique pipe dream. This
answers Billey–McCausland–Minnerath, arXiv:2507.18852v3, Problem 6.1 (as a procedural, not
inequality-based, characterization); Problem 6.2 is not treated. Record, Theorem 1 (Recognition):
for every $w\in S_n$, an integer filling on the inverse-inversion set $I$ is an original southerly
tableau iff its entries lie in $[1,b_x]$ and it passes an ordered-row test; the test takes $O(n^2)$
array operations "and decides every filling in the extremal box of Problem 6.1". Its proof builds
the diagram (crosses exactly at the tested positions) and shows each pipe's cross/bump word (1) is
forced by the filling, so the pipe dream is unique. The record also treats Problems 6.2 (join
recurrence, Theorem 4), 6.4 (mixing bounds, Theorems 6–7) and 6.5 (full-fiber lattice,
Theorem 5), none of which is in the entry. The entry's remark that the scan needs only $O(n)$
working space beyond a mutable input is an implementation note, not a separate statement.

**Outcome.** SAME-OR-WEAKER (record stronger) → recommend **REMOVE**.

**Method.** Different procedure for the same characterization: the record first derives each
pipe's forced word $C^{c_{x,b_x}}L\cdots C^{c_{x,1}}L$ from the depth histogram, then runs the row
rule of its Lemma 2 and checks the multiset of named (vertical, horizontal, depth) triples; the
entry decides cross vs elbow greedily at each tile by comparing $t_{vh}$ with the running budget
$b_v$. Both rest on Billey–McCausland–Minnerath Lemma 5.4 (left-bump count $b_x$) and the
pipe-routing rule.

**Timestamps.** Record created 2026-11-30 05:39:44 UTC (version 1.0, only version), before
2 December 2026.

**Queries.** `pipe dream|Rubey|Billey` (11 hits; only 24668530 on arXiv:2507.18852, the others
Bruhat order, Kazhdan–Lusztig, pattern-avoidance notes); `Problem 6\.1` + `pipe|Rubey`
(24668530 only).

**Proposed catalog lines.** None (removal).

## 4. Wave 10.5 (rank 250) · record 24668602

**Statement.** Entry: for every $q\in S_4$, the number $A_q(n)$ of $p\in S_n$ such that, for
$s=0,1,2,3$, the permutation obtained by moving the first $s$ entries of $p$ to the end avoids the
$s$-fold left rotation of $q$ (Eğecioğlu–Gaiser–Yin, arXiv:2607.20750, Question 6.2) equals, for
$n\ge4$, $[x^n]\sum_{\text{branches}}s^\top(I-xT)^{-1}f$ for finite matrices not depending on $n$
(a rational generating function), built from a first-order encoding of circular $q$-avoiders and an
automaton construction. Record, Theorem 1: for every $q\in S_4$ and $n\ge4$,
$a_q(n)=\sum_\ell s_\ell M_\ell^{\,n-3}f_\ell$ with finite matrices constructed from $q$, and
$\sum_{n\ge4}a_q(n)z^n=z^3\sum_\ell s_\ell(\mathrm{Id}-zM_\ell)^{-1}f_\ell$ is rational. Same
problem (record §1 states it as Open Question 6.2 of arXiv:2607.20750v1), same quantifiers, same
conclusion. The record additionally gives an explicit coefficient-extraction procedure with cost
polynomial in $n$ times the circular count, $a_q(4)=23$, and the $n=8$ values
(4338, 4907, 3758, 3534, 4636, 4658) for the representatives of the source's Table 2 — the same
numbers the entry's replay prints.

**Outcome.** SAME-OR-WEAKER (record slightly stronger) → recommend **REMOVE**.

**Method.** Same: the four-position test reduces to avoiding $q,Rq,\dots,R^{3-s}q$ where $s$ is the
number of the first three positions used; the tail is a linear reading of a circular $q$-avoider;
three marked prefix entries are inserted by their value gaps plus a start tag; circular avoiders
for the representatives 1234, 1342, 1324 (the same three, up to reversal) are coded by Callan's
maximum-based decompositions (arXiv:math/0210014); the filter is first-order and is compiled to a
DFA (track/projection/subset construction). The templates differ in detail (e.g. 1324 grammar
$Z\mid ZA(A\mid BC^*)^*$ in the record vs the entry's operation list with tagged left blocks).

**Timestamps.** Record created 2026-11-30 05:40:42 UTC (version 1.0, only version), before
2 December 2026.

**Queries.** `Ge?cio|Gaiser|2607\.20750` (2 hits: 24668602; 25029514, Rado numbers, unrelated);
`rotation` + `avoid|pattern` (57 hits, scanned by title; only 24668602 on this question —
24700445 and 24668608 concern permutation powers and tree rotations).

**Proposed catalog lines.** None (removal).

## 5. Wave 32.5 (rank 194) · records 24700783 (listed) and 24700781 (found here)

**Statement.** Entry: for the type-$\alpha$ comb $K^\alpha_{s,2}$ (tooth length 2) and
$a_s=A_{321}(K^\alpha_{s,2})$ (OEIS A234282),
$a_s\sim\frac18\binom{3s}{s}\sim\frac{\sqrt3}{16\sqrt{\pi s}}(27/4)^s$; in particular the growth
constant at $t=2$ is $27/4$, the upper endpoint of Defant's Theorem 3.4 (Defant, arXiv:1608.03951,
§4 asks for the growth constant at fixed $t$). Not claimed: $t\ge3$, exact closed form.

*Listed record 24700783* ("Small-root products and exact growth for 321-avoiding beta combs"):
Theorems 1–3 are for the **type-$\beta$** labelling only (generating series as a small-root
product, a finite coefficient sum, and the growth rate $\min_x\prod\ldots$ at each fixed $t\ge2$,
equal to $27/4$ at $t=2$). Its §6 says explicitly that it does not treat the $\alpha$ labelling.
The $\beta$, $t=2$ count is a ternary-Catalan number, which is $\Theta(s^{-3/2})(27/4)^s$, so it is
a different sequence from the entry's ($\Theta(s^{-1/2})(27/4)^s$). **DIFFERENT.**

*Record 24700781* ("Flagged determinants for 321-avoiding alpha combs", same author, created
2026-12-01 00:56:38 UTC, found by the local search below): Theorem 2 gives $A_{321}(s,t)$ for the
$\alpha$ comb for all $s,t$ as a sum over marked sets of flagged binomial determinants (answering
Yakoubov's enumeration question); **Theorem 3: $\lim_{s\to\infty}A_{321}(s,2)^{1/s}=27/4$**,
"settling the width-two case of Defant's growth-rate question". Its width-two parametrization (4),
$w_j+j\le p_j\le s+w_j-1$, is the entry's (1), so the sequences are the same. The record's lower
bound restricts to $k=\lfloor 2s/3\rfloor$ and trims $d=\lfloor s^{4/5}\rfloor$ positions at each
end, which gives the exponential rate only; it contains no statement about the constant factor.
So the growth constant $27/4$ at $t=2$ is in 24700781; the asymptotic equivalent
$a_s\sim\frac18\binom{3s}{s}$ (equivalently the survival-probability product
$\frac14\cdot\frac12$ of the two boundary walks) is not, and is not a trivial corollary of it.

**Outcome.** ENTRY-HAS-MORE (relative to 24700781; DIFFERENT relative to the listed 24700783). In
24700781: the growth constant $27/4$ at $t=2$ (the source question at $t=2$). Only in the entry:
the precise asymptotic $a_s\sim\frac18\binom{3s}{s}$ and the second equivalent.

**Method.** Shared: Defant's Theorem 3.3 width-two bijection to pairs of subsets of $[s]$ and
$[2s]$ with interval constraints, Vandermonde upper bound $\binom{3s}{s}$. Lower bound differs:
record uses trimmed uniform subsets and concentration ($O(s^{3/4})$ deviations) for the rate only;
entry uses local Bernoulli limits at the two ends, geometric gaps, exponential-martingale ruin
probabilities ($1/4$ and $1/2$) and uniform tail control to get the constant.

**Timestamps.** 24700783 created 2026-12-01 00:56:42 UTC; 24700781 created 2026-12-01 00:56:38
UTC; both version 1.0, only version; both before 2 December 2026.

**Queries.** `comb` + `321|linear extension` (12 hits; relevant: 24700781 alpha combs, 24700783
beta combs; 24798645 "321-avoiding exteriors" and 24700749 "shrub and diamond forests" are other
posets); `Defant` (23 hits, scanned by title, none other on combs); `234282` (0 hits).

**Proposed catalog lines.**
- credit_and_scope_notes: `Uses Defant (2016) Thm 3.3 (width-two bijection) and Thm 3.4 (growth bounds). The growth constant 27/4 at tooth length 2 is Theorem 3 of He, Zenodo 10.5281/zenodo.24700781 (created 1 Dec 2026), which also counts all alpha combs by flagged determinants; the beta-comb growth is in He, Zenodo 10.5281/zenodo.24700783. Specific here: the asymptotic constant 1/8, a_s ~ binom(3s,s)/8.`
- scope_summary: `Asymptotic equivalent for 321-avoiding linear extensions of the tooth-length-2 alpha comb (OEIS A234282): a_s ~ binom(3s,s)/8 ~ sqrt(3)/(16 sqrt(pi s)) (27/4)^s, the constant is the product of two boundary-survival probabilities 1/4 and 1/2. The growth constant 27/4 alone is in He, Zenodo 10.5281/zenodo.24700781 (1 Dec 2026).`

**Proposed new title.** `The asymptotic constant 1/8 for 321-avoiding two-level alpha-comb
extensions` (the current title "The exact growth rate and asymptotic count …" leads with the
growth rate, which is in 24700781).

**Rank.** Move down moderately (e.g. by about 30 places): the source's question at $t=2$ (the
growth constant) is answered in 24700781; the entry adds the sharp constant, a genuine refinement.

## 6. Wave 54.2 (rank 198) · record 24700832

**Statement.** Entry: for every $k\ge2$ there is $\pi\in S_{k^3}$ of order exactly 12 such that
$\pi$ and $\pi^2$ both avoid $12\cdots(k+1)$ (i.e. $\pi\in\mathrm{SAv}_{k^3}(\mathrm{id}_{k+1})$),
answering affirmatively the first sentence of Burcroff–Defant, arXiv:1907.09451v2, Question 7.1
("Does there exist a permutation $\pi\in\mathrm{SAv}_{k^3}(\mathrm{id}_{k+1})$ of order greater
than 4 for every $k\ge2$?"); a seed of side $q$ and order $r$ lifts to every $k>q$ with order
$\mathrm{lcm}(3,r)$. The second sentence (all orders in $\mathrm{SAv}_{k^3}(\mathrm{id}_{k+1})$)
is left open. Record: Theorem 1, for $\tau_t=(2,\dots,t+1,1)$, every order of a permutation
**all of whose positive powers** avoid $\tau_t$ divides $\mathrm{lcm}(1,\dots,R_3(t+2;8)-1)$
(Burcroff–Defant Conjecture 7.3); Theorem 2, $\Xi(2341)=\{d: d\mid60\}$ (Question 7.2). The
record never considers strong avoidance ($\pi$ and $\pi^2$ only), the increasing pattern
$\mathrm{id}_{k+1}$, or the size $k^3$; its "finite order spectra" are for the all-powers
condition and patterns $\tau_t$, 2341. Neither statement implies the other (Theorem 1 with
$t=k$ bounds orders of all-power $\tau_k$-avoiders, a different class).

**Outcome.** DIFFERENT. Nothing of the entry is in the record. (The abstract-level match
"finiteness of order spectra … general spectrum open" refers to different questions of the same
§7.)

**Method.** Not applicable.

**Timestamps.** Record created 2026-12-01 00:57:32 UTC (version 1.0, only version), before
2 December 2026.

**Queries.** `Burcroff` (3 hits: 24700832 = Conj. 7.3 and Q 7.2; 24700836 = Conj. 7.2 and
Bóna–Smith Q 5.2 on 132; 24700848 = powerful 321-avoidance); `strong(ly)? avoid|order spectr|2341|cyclic action`
(25 hits, scanned by title; 24700445 counts permutations whose powers avoid finite lists of
patterns, not orders in $S_{k^3}$); `Question 7\.1` + `avoid` (3 hits, other sources). None
treats Question 7.1.

**Proposed catalog lines.** No change required by this record. If the coordinator wants an
explicit non-overlap note: credit_and_scope_notes append `He, Zenodo 10.5281/zenodo.24700832 (1 Dec 2026) treats Conjecture 7.3 and Question 7.2 of the same section (all-power avoidance), not Question 7.1.`

**Rank.** No change on account of this record.

## 7. Wave 19.3 (rank 226) · records 24665844 (listed) and 24554683 (found here, another author)

**Statement.** Entry (self-posed): for $L_n(t)$ the Ehrhart polynomial of the order polytope of
the full face lattice of an $n$-gon (empty face and polygon included), for every fixed $j\ge1$ as
$n\to\infty$, $[t^j]L_n(t)=(-1)^{n-\lfloor j/2\rfloor}\frac{(2n)!}{\pi^{4n}}\cdot
\frac{5(2\pi)^{j-1}}{j!}(1+O_j(1/n))$ for odd $j$ and $\cdot\frac{4n(2\pi)^{j-2}}{j!}(1+O_j(1/n))$
for even $j$; hence every large polygon has a negative linear (odd $n$) or quadratic (even $n$)
coefficient. The entry explicitly excludes the 13-gon counterexample to Lundström–Saud Maia Leite
Question 6.5. Record: Theorem 1, $[t]E_{13}(t)=-298495711/35302608$, and all coefficients of
$E_n$ are positive for $3\le n\le12$; plus the exact formula
$E_n(t)=\sum_{m=1}^{t+1}(t+2-m)\,\mathrm{tr}(K_m^n)$, $K_m(i,j)=\min(i,j)$, which is the entry's
starting identity. The record has no asymptotic statement in $n$, no statement for $j\ge2$ beyond
$n\le13$, and no sign pattern for large $n$.

**Outcome.** DIFFERENT (the entry's theorem is not in the record). Shared ingredient: the
interval-placement trace formula, which the record states (crediting the crown trace and
tridiagonal inverse to Cao and Fu, Section 3) and which the entry rederives; the 13-gon
counterexample, already excluded by the entry, is in the record.

**Method.** Not applicable for the theorem. For the shared trace formula: same (weight $t+2-s$
for the placement of the extreme labels, $\min(i,j)$ transfer matrix).

**Timestamps.** Record created 2026-11-30 05:38:17 UTC (version 1.0, only version), before
2 December 2026.

**Queries.** `Ehrhart` + `polygon` (24665844 only); `Lundstr|order polytope` + `polygon|face lattice`
(24665844 only); `Ehrhart` (11 hits, scanned by title; 24808483, 24959052 other order polytopes,
none asymptotic in the polygon size).

**Outcome against the listed record.** DIFFERENT (the entry's theorem is not in 24665844).
Shared ingredient: the interval-placement trace formula, which the record states (crediting the
crown trace and tridiagonal inverse to Cao and Fu, arXiv:2610.40496, Section 3) and which the
entry rederives; the 13-gon counterexample, already excluded by the entry, is in the record.

**A second, earlier record has the entry's theorem.** The Zenodo API query
`"order polytope" AND polygon` (all authors) returned, besides 24665844, the record
**10.5281/zenodo.24554683**, B. Zuo, "The signs of all Ehrhart coefficients for face lattices of
polygons" (created **2026-11-26 09:20:30 UTC**, version 1.0.0, only version; a source archive with
a manuscript `paper/main.pdf`, Lean 4 sources and certificates; downloaded into a scratch
directory, only the manuscript and `verification/PREVIOUS-WORK.md` were read). Its manuscript
states, with $D_n=(2n)!/\pi^{4n}$ and $a_{n,r}=[q^r]E_n(q)$:
- **Theorem 2:** for each fixed $r\ge1$, as $n\to\infty$,
  $a_{n,r}/D_n=(-1)^{n+(r-1)/2}\,5\cdot2^{r-1}\pi^{r-1}/r!\,(1+O_r(n^{-1}))$ for odd $r$ and
  $(-1)^{n+r/2}\,2^{r-1}\pi^{r-2}(2n)/r!\,(1+O_r(n^{-1}))$ for even $r$. Since
  $5\cdot2^{r-1}\pi^{r-1}=5(2\pi)^{r-1}$, $2^{r-1}\pi^{r-2}\cdot2n=4n(2\pi)^{r-2}$ and
  $(-1)^{n+\lfloor r/2\rfloor}=(-1)^{n-\lfloor r/2\rfloor}$, this is the entry's theorem, constant
  for constant and sign for sign, with the same error term.
- **Theorem 1:** for every $n\ge3$ the coefficient of degree $r$ ($1\le r\le 2n+2$) is negative
  exactly when $2n+2-r\ge27$ and $2n+2-r\equiv0,3\pmod 4$; exactly $\max(0,n-12)$ coefficients are
  negative. This is the exact all-$n$, all-$j$ sign pattern that the entry lists as "a distinct
  question" it does not prove.
- It also states fixed-codimension asymptotics and a two-term approximation uniform in the degree.

Method: the same route — the width-weighted trace $\sum_m(q+2-m)\,\mathrm{tr}(T_m^n)$ with the
min-kernel, $\det(I-zT_m)\cos\theta=\cos((2m+1)\theta)$ at $z=4\sin^2\theta$, the logarithm and
Euler's cosine product for $[s^{2k}]\log\sec s$, $(\arcsin w)^{2k}$ coefficients bounded via
$(\arcsin w)/w\preceq(1-w^2)^{-1}$, and dominance of the diagonal term $k=n$; the record encodes
the degree-$r$ extraction by a generating function $H_r(s)$ and Cauchy estimates where the entry
uses Bernoulli polynomials.

**Outcome.** SAME-OR-WEAKER (the earlier record 24554683 is stronger) → recommend **REMOVE**.
(The listed record 24665844 alone would have left the entry intact.) No review report was written
and the entry was not edited.

**Timestamps.** 24665844 created 2026-11-30 05:38:17 UTC; 24554683 created 2026-11-26 09:20:30 UTC;
both before 2 December 2026.

**Queries.** Local file of He's abstracts: `Ehrhart` + `polygon` (24665844 only);
`Lundstr|order polytope` + `polygon|face lattice` (24665844 only); `Ehrhart` (11 hits, scanned by
title; 24808483, 24959052 other order polytopes). Zenodo API, all authors (newest, 25):
`"order polytope" AND polygon` → 24665844, **24554683**; `"face lattice" AND Ehrhart` → the same
two; `2504.05123` → 0; `crown AND Ehrhart` → He 24959052, 24808483, an anonymous preorder-polytope
note 24235777 (not on this question). arXiv API: `abs:Ehrhart AND abs:"face lattice"`,
`abs:Ehrhart AND abs:crown` (Cao–Fu 2610.40496, the source), `abs:"order polytope" AND abs:polygon`,
`abs:"Ehrhart positivity" AND abs:"order polytope"` → nothing with the asymptotic.

**Proposed catalog lines.** None (removal). For `EXCLUSIONS.md`: `Wave 19.3 — the fixed-degree asymptotics and eventual signs of the Ehrhart coefficients of polygon face-lattice order polytopes are Theorem 2 of B. Zuo, Zenodo 10.5281/zenodo.24554683 (created 26 Nov 2026), whose Theorem 1 also gives the exact sign pattern for every n.`

---

## Additional record found

- **24700781** ("Flagged determinants for 321-avoiding alpha combs", created 2026-12-01 00:56:38
  UTC): exact $\alpha$-comb count for all $s,t$ and the growth constant $27/4$ at $t=2$. This,
  not the listed 24700783 (beta combs), is the record that overlaps Wave 32.5.
- **24554683** (B. Zuo, "The signs of all Ehrhart coefficients for face lattices of polygons",
  created 2026-11-26 09:20 UTC): contains Wave 19.3's theorem (its Theorem 2) and the exact sign
  pattern for every $n$ (its Theorem 1). Another author; not in `review/ZENODO-OVERLAPS.md`.

## Requests for the coordinator

- Remove Wave 54.7, Wave 56.2, Wave 10.5 and Wave 19.3 (SAME-OR-WEAKER; for Wave 19.3 the
  earlier work is Zuo's record 24554683, not the listed He record); log in
  `review/RANKING-CHANGES.md` and `EXCLUSIONS.md`.
  For Wave 54.7, the only material not in the record is the odd-profile recursion, which the entry
  itself says is not counted; if the coordinator prefers to keep it, its scope would be "a
  polynomial-time recursion for flattened Stirling permutations with an arbitrary (odd-containing)
  run profile" and it should rank at the bottom.
- `review/ZENODO-OVERLAPS.md`: Wave 32.5 should point to 24700781 (alpha combs, Theorem 3 growth
  $27/4$) as well as or instead of 24700783 (beta combs, different); Wave 54.2 is DIFFERENT and can
  be dropped from the overlap table; Wave 19.3 is DIFFERENT from the listed 24665844 but its theorem
  is in Zuo, 24554683 (26 Nov 2026), which the all-author table should list; the "still to be
  compared" line should list the outcomes below.
- Kept with scope narrowed: Wave 52.4 and Wave 32.5 (catalog lines, titles and rank suggestions
  in sections 1 and 5; details in their review reports).

## Summary

| ID | Rank | Record | Record created (UTC) | Outcome | What only the entry has | Recommendation |
|---|---|---|---|---|---|---|
| Wave 52.4 | 182 | 24669976 | 2026-11-30 05:59 | ENTRY-HAS-MORE | closed-form bare-theta classification by (a,b,c) | KEEP-rescoped, move well down |
| Wave 54.7 | 183 | 24700487 | 2026-12-01 00:51 | SAME-OR-WEAKER | (odd-profile recursion, disclaimed by the entry) | REMOVE |
| Wave 56.2 | 242 | 24668530 | 2026-11-30 05:39 | SAME-OR-WEAKER (record stronger) | nothing | REMOVE |
| Wave 10.5 | 250 | 24668602 | 2026-11-30 05:40 | SAME-OR-WEAKER (record stronger) | nothing | REMOVE |
| Wave 32.5 | 194 | 24700783 (DIFFERENT); 24700781 | 2026-12-01 00:56 (both) | ENTRY-HAS-MORE vs 24700781 | the constant 1/8 in a_s ~ binom(3s,s)/8 | KEEP-rescoped, move down |
| Wave 54.2 | 198 | 24700832 | 2026-12-01 00:57 | DIFFERENT | everything (Question 7.1 vs Conj. 7.3 / Q 7.2) | KEEP |
| Wave 19.3 | 226 | 24665844 (DIFFERENT); Zuo 24554683 | 2026-11-30 05:38; 2026-11-26 09:20 | SAME-OR-WEAKER vs 24554683 (stronger) | nothing | REMOVE |
