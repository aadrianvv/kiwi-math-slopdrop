# Novelty audit: bundle `linext` (extremal numbers of linear extensions vs. comparable pairs)

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. This audit covers novelty only. Proofs were assumed correct and not checked.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R012 `entropy.md` (both exponential rates at every fixed interior density, plus the clique-body volume bound for general graphs) | NEW, CLOSE PRIOR ART | medium | McDiarmid–Penman–Iliopoulos, Order 35 (2018) / arXiv 1603.02901 (non-matching constants c1..c4, Conj. 12(a), 13(a)); Kahn–Kim (1995) entropy bounds; Harremoës–Topsøe (2001); Saint-Raymond; containers | I found no paper that determines the limits. The 2025 Chan–Pak survey still points only to MPI for the asymptotics. The ingredients are all known, but combining them into a sharp edge-density volume bound looks new. |
| R019 `sparse.md` (Fishburn–Trotter linear regime m = an+b: eventual maximizers) | PARTLY KNOWN | medium | Fishburn–Trotter, Discrete Math. 103 (1992), Thm 2 (all k < n); Fishburn, "Linear extensions of semiorders II", Order 16 (1999) (all k ≤ 2n−3) | The cases 0 < a < 2, and a = 2 with b ≤ −3, are already covered by the exact results of FT92 and Fishburn 1999 (per the zbMATH review). The cases a > 2, and a = 2 with b ≥ −2, look new. |
| R018 `polynomial.md` (secondary: sharp polynomial prefactor B(n,p), non-convergence when b(p) is irrational) | NEW | medium-low | Same as R012; Brightwell–Tetali (2003/04) entropy upper bounds for layered posets | This refines R012. Nothing on prefactors at fixed density was found. |

## Findings that matter most

1. **R019 overlaps Fishburn (1999).** zbMATH review Zbl 0968.06001 (OPENED) says Fishburn's Part II "specif[ies] M_n(k) for all k ≤ 2n−3". Under the slope-a parametrisation, that range is every a < 2 together with a = 2, b ≤ −3. The range 0 < a < 1 is FT92 Theorem 2 itself: the star with e = n!/(k+1) (OPENED, p. 27 of the scan). So the "Proposed theorem" re-derives known cases (eventually, not for all n) for a < 2. The genuinely new content is a > 2, and a = 2 with b ≥ −2. `sparse.md` does cite Fishburn 1999 for m ≤ 2n−3, but the theorem statement and `sparse-prior.md` do not say which part of the classification this makes old. As a consistency check (my own inference), the rules for a = 1 reproduce FT92's results: (n−1,1) for k = n with n ≥ 9, and the pair (n−2,2), (n−1,1,1) for k = n+1 with n ≥ 16.
2. **R012 appears to be the first determination of the MPI rates.** OpenAlex lists only two works citing MPI 2018 (Kravitz–Sah 2020; Chan–Pak 2025). The Chan–Pak survey (arXiv 2311.02743v2, Feb 2025, OPENED §11.6) calls the Fishburn–Trotter result "a rare extremal result" and cites MPI only for "the asymptotic analysis". It mentions no resolution. My arXiv, web, zbMATH and OpenAlex searches found no later treatment.
3. **The repository's "parameter discrepancy" note on MPI Conjecture 12(a) is correct.** In arXiv v3, eq. (8) gives comp(Ã(n,k)) ≥ (1−1/k)·C(n,2) (OPENED). §7 nevertheless writes comp(Ã(n,k)) ∼ δ·C(n,2) with δ = 1/k, and states 12(a) as (f⁺(n,1/k)/n!)^{1/n} → 1 − 1/k. Under R012's formula the printed 12(a) would fail for k ≥ 3. My own arithmetic gives a rate of e^{−h(2/3)} ≈ 0.597, not 2/3, at density 1/3. This is evidently a slip in the source: R012 proves the intended statement and refutes only the literal one. The repository describes this carefully and fairly.

---

## R012 — `research/early/extensions/entropy.md`

### 1. Claim
For fixed 0<δ<1, f⁺(n,δ) = max{e(P): m(P) ≥ δ·C(n,2)} and f⁻(n,δ) = min{e(P): m(P) ≤ δ·C(n,2)} satisfy
lim (f⁺/n!)^{1/n} = e^{−h(1−δ)} and lim (f⁻)^{1/n} = e^{h(δ)}. Here h(x) is the minimum Shannon entropy of a probability vector with collision probability x, which has an explicit form: k equal masses plus one smaller mass. The extremizers, up to subexponential factors, are ordered antichain layers (for f⁺) and disjoint chains (for f⁻).
For arbitrary graph sequences with edge density → δ, the file also gives limsup |K(G)|^{1/n} ≤ e^{−h(1−δ)}, where K(G) is the clique-constrained body, which equals the stable set polytope for perfect graphs. It gives the dual lower bound too.
Consequences: MPI Conjecture 13(a) holds. Conjecture 12(a) holds at the antichain example's actual density 1−1/k.
Linked files (stability, polynomial factors, exact optimizers) are outside this item.

### 2. Source problem
C. McDiarmid, D. Penman, V. Iliopoulos, "Linear Extensions and Comparable Pairs in Partial Orders", *Order* 35 (2018) 403–420, DOI 10.1007/s11083-017-9439-y, arXiv:1603.02901. I OPENED v3 (Oct 2018).
- Theorem 1 gives only constants c1(δ) < (f⁺/n!)^{1/n} < c2(δ) and c3 < (f⁻)^{1/n} < c4.
- §7 asks "Can we improve the values c_i(δ)?". It then states **Conjectures 12 and 13**, both two-part, for δ = 1/k, and suggests studying clique-polytope volumes for other perfect and general graph classes. The intro conjectures the δ = 1/2 rates 1/2 and 2.
- So the "conjecture" label is accurate for 12/13. The all-density rates are a natural answer to the open question "improve c_i(δ)". The repository does not overstate this.
- The repository's claim about the version history (v1 asks for better constants and the interval-order constant; v2/v3 add the conjectures) was not checked against v1/v2 separately. I opened only v3, which contains both.

### 3. Prior and related results
- **MPI 2018** (OPENED): non-sharp constants, for example c2(δ) = min(2^{−cδ}, 2(1−δ)), and the Ã/C̃ examples. It does not determine the limits.
- **Kahn–Kim, "Entropy and sorting"**, JCSS 51 (1995) 390–399 (UNVERIFIED directly; statement OPENED as Thm 3.16 in Chan–Pak arXiv 2311.02743). It bounds log e(P) within constant factors via the graph entropy H(P). This does not give sharp rates in terms of the number of comparable pairs.
- **Brightwell–Tetali, "The number of linear extensions of the Boolean lattice"**, Order 20 (2003), DOI 10.1023/b:orde.0000034596.50352.f7 (OPENED, CDAM report LSE-CDAM-2003-19). It gives entropy upper bounds for ranked posets with prescribed up/down degrees (Thm 1.3, 1.4). It explicitly distinguishes its problem from Fishburn–Trotter's. This is a neighbouring method (entropy), not the same statement.
- **Harremoës–Topsøe**, "Inequalities between entropy and index of coincidence derived from information diagrams", IEEE Trans. IT 47 (2001), DOI 10.1109/18.959272. Crossref metadata OPENED; content UNVERIFIED. This is the known scalar ingredient, minimum entropy at fixed index of coincidence. The repository credits it.
- Saint-Raymond's volume-product inequality, Stanley's order/chain polytope (1986), and hypergraph containers (Balogh–Morris–Samotij, arXiv 1204.6530; Saxton–Thomason, arXiv 1204.6595) are standard and credited. Not re-opened.
- **Artstein-Avidan–Sadovsky–Sanyal**, "Geometric inequalities for anti-blocking bodies", arXiv 2008.10394 (abstract OPENED). Volume and Mahler inequalities for anti-blocking bodies, with poset applications (Sidorenko-type). Not an edge-density extremal result.
- **Iriarte Giraldo**, "Graph orientations and linear extensions", arXiv 1405.4880 (abstract OPENED). New bounds for the stable polytope volume, but for random graphs and orientations. Not the extremal question.
- **Harangi–Niu–Bai**, graphon entropy, arXiv 2208.14899 (abstract OPENED). Not the same problem.
- **Chan–Pak survey**, "Linear extensions of finite posets", arXiv 2311.02743v2 (Feb 2025), EMS Surveys DOI 10.4171/emss/97 (OPENED). §11.6 lists FT92 and MPI18 as the state of the art and mentions no resolution.
- **Kravitz–Sah**, "Linear extension numbers of n-element posets", Order (2020), arXiv 1906.06036 (title OPENED). Concerns which values e(P) can take. Not this problem.

### 4. Method
The global strategy is standard: an entropy/volume correspondence via Stanley's transfer, polarity, and Kahn–Kim style entropy. The scalar minimum-entropy fact is classical. The specific new pieces are the mixture inequality E h(X) ≥ h(E max(X,Y)) applied to random tight cliques, and the container-plus-sampling conversion from a pointwise entropy bound to a volume bound. These do not look routine. Once one guesses that the answer is the minimum-entropy vector, the result is plausible to experts but not an immediate corollary.

### Verdict: NEW, CLOSE PRIOR ART (medium)
No overlapping theorem was found. Confidence is not high because it rests on negative search plus sparse citation metadata (OpenAlex: 2 citing works), and I could not search Google Scholar.

---

## R019 — `research/early/extensions/sparse.md`

### 1. Claim
Fix rational a > 0 and b such that m = an+b is an integer for infinitely many n. Let r = ⌈a⌉. For all sufficiently large admissible n, the maximum of e(P) over posets with exactly m comparable pairs has order n!·n^{−r}, and the maximizers are classified:
- **a = r and c = b + r² ≥ 0:** the maximum is r!(n−r)!/(c+1). The maximizers are an ordinal sum of lower centres, leaves and upper centres, with a single c-edge star inside either the centres or the leaves.
- **Otherwise:** r bottom centres with nested successor sets among n−r isolated leaves. The degree rule is either balanced or "r−1 full degrees plus a remainder", chosen by comparing F_1 and F_r. There is a single transition and no tie.

There is no effective threshold for "sufficiently large". The file also notes that a = 0 follows from the FT star theorem.

### 2. Source problem
P. C. Fishburn and W. T. Trotter, "Linear extensions of semiorders: a maximization problem", *Discrete Math.* 103 (1992) 25–40, DOI 10.1016/0012-365X(92)90036-F. I OPENED the author scan at trotter.math.gatech.edu/papers/76.pdf. §5, p. 40 reads: "we have seen that, for a few cases, the optimal semiorder patterns that realize e(n,k) when k = an+b for fixed a and b are all similar when n is large. Is this true in general and, if so, can these patterns be described in a simple way?" The repository quotes and describes this accurately as an informal question, not a conjecture. The p. 27 examples for k = 3n−6 (OPENED) are also described accurately: no optimality is claimed, and the crossover is at n = 129.

### 3. Prior and related results
- **FT92 (OPENED):** Theorem 1 says every realizer is a semiorder. For all k < n, the unique realizer is r = (k), with e = n!/(k+1). This already covers 0 < a < 1, which in `sparse.md` is the case r = 1 with degree m. FT92 also handles k = n (realizer (n−1,1) for n ≥ 9) and k = n+1 (realizers (n−2,2) and (n−1,1,1) for n = 14 and n ≥ 16), so a = 1 with b = 0, 1.
- **P. C. Fishburn, "Linear Extensions of Semiorders: II", *Order* 16 (1999) 335–396**, DOI 10.1023/A:1006466932096. Crossref metadata OPENED. The zbMATH review Zbl 0968.06001 (OPENED) says: "In this paper the authors specify M_n(k) for all k ≤ 2n−3." That covers every slope 0 < a < 2, plus a = 2 with b ≤ −3, presumably for all n, possibly with small exceptions. I could not open the full text (Springer paywall). So I did not check whether its answer matches `sparse.md`'s rules in the range 1 < a < 2. In particular I did not check the F_1-versus-F_r switch for r = 2, i.e. whether Fishburn already found this transition.
- I found no later work on the FT problem. OpenAlex lists 10 works citing FT92. The relevant ones are Fishburn 1999, Brightwell–Tetali 2003, MPI 2017/18, Chan–Pak 2025, Trotter's 1997 chapter and Suck's encyclopedia entries. OpenAlex shows 0 citers of Fishburn 1999. Neither the Chan–Pak survey nor MPI mentions any linear-regime classification.

### 4. Method
The method is probabilistic: independent uniform labels, extraction of r high-degree "centres", and an explicit nested integral W(d) over orderings with a convexity analysis. It is natural, but the explicit degree rule with its F_1/F_r transition is not a routine corollary of FT92.

### Verdict: PARTLY KNOWN (medium)
The part with a < 2, and a = 2 with b ≤ −3, is covered by FT92 Theorem 2 (for a < 1) and Fishburn 1999 (for k ≤ 2n−3), and those are exact results. The new part is a > 2, and a = 2 with b ≥ −2. Confidence is medium because I verified Fishburn 1999's scope only through the zbMATH review.
**Attribution flag:** `sparse.md` and `sparse-prior.md` cite Fishburn 1999 but present the theorem for all a > 0 without separating out the known range.

---

## R018 (secondary) — `research/early/extensions/polynomial.md`

### 1. Claim
For 1/k < p < 1/(k−1), every graph sequence with p_G → p satisfies |K(G)| ≤ (1+o(1)) C(p) n^{(k−1)/2} e^{−nH(p)}, and this is sharp for near-balanced complete multipartite graphs. Consequently f⁺(n,1−p)/n! and 1/f⁻(n,p) are ≍ B(n,p_n), with the stated one-sided limits. Neither ratio converges when b(p) is irrational.

### 2. Source
The source is the MPI §7 rate question (see R012). The multiplicative refinement is the repository's own extension, and `prefactor-prior.md` correctly says so.

### 3. Prior results
Nothing found beyond the R012 items. Lee–Ju arXiv 1507.07623 is cited by the repository for a volume recurrence (not opened; light pass).

### 4. Method
It depends on R012's stability, the deletion localisation and Dirichlet integrals. The ingredients are standard; the statement is new as far as I could find.

### Verdict: NEW (medium-low)
This was a light pass and depends on R012 being new.

---

## Searches run
- WebSearch, extended mode:
  - "McDiarmid Penman Iliopoulos linear extensions comparable pairs conjecture resolved"
  - "maximum number of linear extensions poset given number of comparable pairs arXiv 2024 2025"
  - a query on MPI conjectures with entropy / collision probability
  - graph entropy vs. edge count / Turán
  - stable-set or chain polytope volume vs. edges
  - "minimum number of linear extensions" with comparable pairs
  - Fishburn semiorder maximisation at k ≈ 2n, 3n
- arXiv API, title/abstract searches: "linear extensions" with "comparable pairs", semiorder(s), "comparability graph" + maxim*, "number of linear extensions" + extremal/maximum/minimum, Fishburn + Trotter, "stable set polytope" + volume, "clique polytope" + volume, "chain polytope" + volume, "order polytope" + volume + extremal, "graph entropy" + "edge density". The only relevant hits were MPI and Iriarte. Recent irrelevant hits: 2601.14482, 2603.22565, 2609.17344, 2401.09723.
- OpenAlex citing-works lists for MPI 2018, FT92 and Fishburn 1999.
- zbMATH API: search plus reviews of Zbl 0758.06002 (no review text available) and Zbl 0968.06001.
- Crossref metadata for Fishburn 1999 and Harremoës–Topsøe.
- Local repositories: `solved/` (README, CONTENTS, results) has no linear-extension or comparable-pairs result. Its only Fishburn item is "fishburn-polygon-rigidity", which is unrelated, and its McDiarmid mentions are the concentration inequality. `kiwi-main/` has no overlapping result. **No overlap with the competing collection.**

## Limits
- I did not read the full text of Fishburn 1999 or Kahn–Kim 1995.
- Google Scholar was not used. Semantic Scholar was not relied on.
- OpenAlex citation lists may be incomplete.
- I did not check the claimed version-by-version history of arXiv 1603.02901 (v1, v2).
- A negative search does not establish novelty.
