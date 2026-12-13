# Novelty audit: bundle "sandpile"

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Date of check: 12 December 2026. This is a novelty and prior-art audit only. The proofs were not checked.
Statement files are under `research/algebranew/`.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R002 (window.md, LEAD) | NEW, CLOSE PRIOR ART | medium | Jung–Lee–Yu arXiv:2603.12879 (Thms 1.7, 1.10, Remark 1.8, §5); Wood arXiv:1402.5149 | JLY prove Wood's law for G(n,β) only when β ≥ c log n/n with c>1 on the complete host, and show universality fails at c=1. I found no result on the additive window nq − log n = O(1) that tracks isolated vertices, and none on deterministic dense hosts. The method is JLY's Fourier/Hom-moment framework plus Wood's moment-determinacy theorem. |
| R003 (hitting.md) | NEW, CLOSE PRIOR ART | medium-low | JLY 2603.12879; Wood 1402.5149; Mészáros 1806.03736 §8 (even-diagonal 2-adic law); Lee 2201.09572 (joint cokernels of P_i(A), Haar, non-symmetric); Addario-Berry–Eslava 1304.1779 | I found no joint law for several pencils aD − A − bI of one sparse random graph, and none at the isolated-vertex hitting time. The individual limit laws are known, including the parity-corrected law at 2 (Mészáros Lemmas 8.11–8.12, credited there to Wood). |
| R092 (PROOF.md, bipartite) | NEW, CLOSE PRIOR ART | medium | Singhal arXiv:2607.10056 (odd p, and 2-rank law for all p); FKSW arXiv:2607.08607 (Conj. 1.3, Thm 1.10 moments); Mészáros 1806.03736 §8 (fixed-parity method) | As of the July 2026 sources, the p=2 case of FKSW Conjecture 1.3 is explicitly open: the moments match but do not determine the law. I found no later proof. The argument combines Singhal's restricted moments with Mészáros's parity-splitting method. |
| R004 (refresh.md) | NEW | low-medium | Van Peski 2312.11702 (dynamical p-adic cokernel limits); Lvov 2408.06492 (Cohen–Lenstra Markov chain); Lee 2201.09572 (independence of cok(A), cok(A+B_n)) | I found nothing on decorrelation of sandpile groups or cokernels along the Erdős–Rényi edge process after a given number of edge additions, and nothing like the fixed-gap covariance 2(p−1)p^{−m}. This got only a light search. |

The three findings that matter most:
1. **The lead claim (R002) builds directly on a March 2026 preprint.** JLY (arXiv:2603.12879) already settle the multiplicative-threshold question, Wood's law for β = c log n/n with c > 1. Their §5 shows universality fails at c = 1 because of zero rows/columns, and their Remark 1.8 ties this to connectivity. R002's contribution is the critical window (λ = O(1), isolates retained as a Poisson free rank independent of the finite part) and deterministic dense hosts. Neither appears in JLY or anywhere else I searched. The parallel "additive endpoint" problem for *non-symmetric matrices over F_p* was handled separately by Shen (arXiv:2609.01413, Sept 2026, condition nα − log n → ∞). That is close in spirit, but it does not cover symmetric matrices, graphs or the window itself. The repository does not mention Shen; it should.
2. **The bipartite p = 2 case (R092) is a real open target.** FKSW pose Conjecture 1.3 themselves. Singhal (2607.10056) proves the odd-p case and the 2-rank distribution for all p, and states that for p = 2 the moments do not determine the law. The repository's description of the conjecture and of Singhal's results checks out. I found no later proof (arXiv listing to 12 Dec 2026, web search).
3. **None of the four claims overlaps the competing collection (`solved/`) or the older `kiwi-main/` collection.** Grepping for "sandpile" and "cokernel" turned up only unrelated uses.

---

## R002 — sandpile law in the connectivity window (LEAD)

### 1. Claim (from window.md)
Let G_n be any simple graph on n vertices with minimum degree ≥ (1/2+ε)n. Keep each host edge independently with probability q ≤ 1/2, and assume λ_n = Σ_v (1−q)^{d_v} = O(1). Then:
- with high probability, the non-isolated vertices form one connected component;
- in total variation, the pair (isolated set I, tuple of Sylow p-parts of the torsion of X = Z^n_0/im L for a fixed finite prime set) is asymptotically independent;
- I behaves like independent vertex selection with probabilities (1−q)^{d_v}, and the Sylow parts follow Wood's symmetric law, independently over the primes;
- the free rank equals |I| with high probability. For G(n,(log n + c)/n) this gives a Poisson(e^{−c}) free rank, independent of the finite part.

Stated limits of scope: only finite prime sets (no global law over all primes); no canonical pairing; balanced bipartite hosts are excluded.

### 2. Source problem
No single posed problem. The natural source is JLY's sharp-threshold paper:
- **Jiwan Jung, Jungin Lee, Myungjun Yu**, "Sharp threshold for universality of cokernels of classical random matrix models over the p-adic integers", arXiv:2603.12879 (13 Mar 2026). **OPENED** (full PDF).
  - Theorem 1.7: Wood's law for S_{Γ,p} when β_n ∈ [c log n/n, 1 − c log n/n] with c > 1. Theorem 1.10 gives the matching Sur-moments.
  - Remark 1.8: connectivity threshold at log n/n, so the sandpile law "also has a sharp threshold".
  - §5: universality fails at α_n = log n/n because of zero columns.
  - §6 sketches finite prime sets.
  - The intro cites Wood's ICM 2022 survey, Open Problems 3.3 and 3.10, as raising sparsity questions (I did not open the ICM survey; UNVERIFIED).

The repository's PRIOR-WORK.md and window.md describe JLY accurately: Theorems 1.7 and 1.10, Remark 1.8, complete hosts with c > 1.

### 3. Earlier and neighbouring results
- **M. M. Wood**, "The distribution of sandpile groups of random graphs", arXiv:1402.5149 (JAMS 30 (2017)). OPENED (abstract). Fixed q.
- **H. H. Nguyen, M. M. Wood**, "Local and global universality of random matrix cokernels", arXiv:2210.08526. OPENED (PDF, grepped).
  - Dense G(n,q).
  - Its concluding remarks call extension "to random sparse graphs and matrices" an interesting problem, "not impossible, especially when q ≥ n^{−1+ε}". This means the sparse-graph regime was open as of 2022.
- **H. H. Nguyen, M. M. Wood**, "Random integral matrices: universality of surjectivity and the cokernel", arXiv:1806.00596. OPENED (listing). Non-symmetric case with α_n ≥ Δ log n/n for every Δ (as quoted by JLY, Thm 1.1).
- **E. Hodges**, "The distribution of sandpile groups of random graphs with their pairings", arXiv:2311.07078. OPENED (abstract). Fixed q, with pairings.
- **J. Lee**, "Sharp threshold for universality of cokernels of random matrices over finite fields", arXiv:2511.13070. OPENED (abstract). c > 1, non-symmetric, F_p.
- **Jiahe Shen**, "Sharp Threshold for Universality of Rational Canonical Forms over a Finite Field", arXiv:2609.01413 (Sept 2026). OPENED (abstract; full text grepped, no graphs or sandpile).
  - Proves the *additive* endpoint nα_n − log n → +∞ for non-symmetric F_p matrices, "resolving the additive endpoint case explicitly left open" by Lee.
  - This is the nearest analogue of R002's "additive window" idea. It covers neither symmetric matrices, Laplacians nor the λ = O(1) window. **The repository does not cite it.**
- **Jiahe Shen**, "Universality thresholds for p-adic roots", arXiv:2612.14187 (9 Dec 2026). OPENED (abstract and intro). Sharp additive threshold for p-adic root statistics and Cheong–Yu polynomial cokernels. Non-symmetric; no graphs.
- **Jiwan Jung, Jungin Lee**, "Sharp universality thresholds for random profinite groups", arXiv:2611.09477. OPENED (abstract). No graphs.
- **Deterministic missing entries:** these are related only for non-symmetric Haar or ε-balanced matrices, never for graph Laplacians on dense hosts.
  - Kang–Lee–Yu, arXiv:2409.01226 (fixed zero entries).
  - Jang–Kaplan–Lee–Yu, arXiv:2606.06993 (prescribed zero patterns).
  - Lee–Park, arXiv:2606.02180 (inhomogeneously balanced columns).
  - All OPENED (abstracts).
- **Connectivity part:** P(connected) → e^{−λ}, and connectivity of random subgraphs of hosts with minimum degree ≥ (1/2+ε)n, are classical or standard random-graph facts. Erdős–Rényi for K_n is cited by JLY Remark 1.8. I did not search the literature on random subgraphs of Dirac graphs; UNVERIFIED that the deterministic-host connectivity statement is new by itself (it is very probably known or routine).

Not found: any paper or preprint giving the sandpile (or symmetric-cokernel) law for nq − log n = O(1) together with isolated vertices, or for sparse sampling of general dense hosts.

### 4. Method
The method is standard in kind:
- JLY's Hom-moment Fourier framework, with isotropic subgroups and entropy counting;
- a Poisson inclusion–exclusion over isolated vertices;
- Wood's moment-determinacy theorem.

The decomposition "isolates contribute Z^{|I|}, and the rest is Wood's law" is the natural guess once JLY's §5 and Remark 1.8 are read. Experts would probably see the complete-host case as an expected but non-trivial refinement. The deterministic-host extension (min degree > n/2) and the critical-window error analysis (§4 of the draft) are the parts that go beyond JLY.

### Searches run
- arXiv API:
  - `abs:sandpile AND abs:random`;
  - `abs:"sandpile group"`;
  - `abs:cokernel AND abs:sparse AND abs:graph`;
  - `abs:sandpile AND abs:connectivity`;
  - `abs:cokernel AND abs:random AND abs:graph`;
  - `abs:cokernel AND abs:threshold`;
  - `abs:"Erdos-Renyi" AND abs:cokernel`;
  - `abs:cokernel AND abs:Laplacian`;
  - author listings for Jiahe Shen, Jungin Lee, Jiwan Jung, Roger Van Peski and András Mészáros (all sorted by date, through Dec 2026).
- Full-text greps of 2603.12879, 2609.01413, 2612.14187, 2611.09477, 2601.09704 and 2210.08526.
- WebSearch (extended): sandpile group / sparse Erdős–Rényi / connectivity threshold / isolated vertices; hitting time / Smith normal form.

Limits: Google Scholar citation lists of JLY were not checked, and neither were zbMATH or Crossref. A preprint posted in the last days might be missed.

---

## R003 — joint Smith laws at the hitting time (secondary)

### 1. Claim
Consider the complete-graph edge process stopped at τ, the disappearance of the last isolated vertex (equivalently, the first connected time). Take fixed triples (p_i, a_i, b_i) with pairs distinct mod p_i, and with any pair ≡ (1,0) actually equal to (1,0). Then the p_i-primary cokernels of a_i D − A − b_i I are jointly asymptotically independent of each other and of τ. The laws are:
- Wood's symmetric law, except that
- at p = 2 with a, b both even, the law is the parity-corrected ν_{n mod 2}(G) = 1_{r(G)≡n} 2^{r(G)} P_2(G).

A fixed-time version holds on dense deterministic hosts in the window, conditioned on no isolates.

Example: at odd p, the adjacency matrix, the signless Laplacian and the sandpile group give independent limits.

### 2. Source
No posed problem is cited; this is self-posed. JLY's introduction "discusses joint cokernel universality" (per hitting.md; not checked line by line).

### 3. Prior work
- Wood 1402.5149 (OPENED, abstract): sandpile group at fixed q; independence over finitely many primes.
- Nguyen–Wood 2210.08526 (OPENED): symmetric (adjacency-type) and Laplacian cokernels separately, dense.
- **A. Mészáros**, "The distribution of sandpile groups of random regular graphs", arXiv:1806.03736v4. OPENED (PDF).
  - §8, Lemmas 8.11–8.12: Haar symmetric 2-adic matrices with even diagonal have Sur-moments 2^{rank}|∧²V| and limit law 2^{rank(G)}·(Wood's symmetric law) on groups of rank ≡ n mod 2.
  - Lemma 8.12 is credited there to Wood.
  - **So the parity-corrected law ν is known.** The claim's novelty lies in the joint statement and the sparse stopped setting, not in that law.
- **J. Lee**, "Joint distribution of the cokernels of random p-adic matrices", arXiv:2201.09572 (OPENED, abstract): joint limit of cok(P_i(A)) for distinct irreducible residues, Haar *non-symmetric* A; also independence of cok(A) and cok(A+B_n).
- **J. Jung, J. Lee**, "Joint distribution of the cokernels of random p-adic matrices II", arXiv:2304.03583 (OPENED, abstract).
- **G. Cheong, M. Yu**, arXiv:2303.09125 (listed; not opened beyond title).
- **L. Addario-Berry, L. Eslava**, "Hitting time theorems for random matrices", arXiv:1304.1779 (OPENED, abstract): invertibility at the moment the last zero row/column disappears, including a symmetric Bernoulli version.
- Basak–Rudelson's sharp invertibility threshold for sparse random graph adjacency matrices is cited in Shen 2612.14187 (UNVERIFIED; not opened).

Not found: any joint law for several diagonal shifts or pencils of the *same* random graph (adjacency together with the Laplacian), and any cokernel law at the connectivity hitting time.

### 4. Method
Extension of the R002 machinery, with standard stopping-time conditioning (fix the last edge). The marginal laws come from Wood, Mészáros §8 and FKSW. Novel only as a joint and stopped statement.

### Searches
- arXiv: `abs:cokernels AND abs:joint AND abs:random`; `abs:cokernel AND abs:symmetric AND abs:joint`; `abs:"hitting time" AND abs:matrix AND abs:rank`.
- WebSearch: joint distribution of sandpile group and Smith group.

Lighter pass. Citations inside hitting.md (Lvov–Van Werde 2603.26932, Xiang 2610.11047, Addario-Berry–Eslava) exist and are described plausibly (OPENED abstracts). I did not check the citation of Lee 2201.09572 as "polynomial shifts of Haar matrices" beyond its abstract, which matches.

---

## R092 — Sylow 2-subgroup of sandpile groups of random bipartite graphs (secondary)

### 1. Claim
Take G(n, ⌈αn⌉, u) with 1/2 < α ≤ 1 (more generally, i.i.d. Z_2 weights with both parities possible). The Sylow 2-part of the sandpile group converges in total variation to ν(G) = 2^{r(G)−1} P^{Sym}_{∞,2}(G). This is the p=2 case of FKSW Conjecture 1.3. Also claimed:
- a joint law with the degree vectors mod 2^a;
- an obstruction showing that the rank law alone does not determine the law.

The draft makes no claim at the critical ratio or for the pairing.

### 2. Source problem
- **J. Fulman, N. Kaplan, D. Singhal, S. O. Warnaar**, "Sandpile groups of random bipartite graphs and families of distributions with the same moments", arXiv:2607.08607v1 (9 Jul 2026). OPENED (PDF).
  - Conjecture 1.3 is stated ("We pose the following conjecture") for every prime p, with 1/p < α ≤ 1 and 0 < u < 1. The p=2 law is 2^{l(λ)−1} P^{Sym}_{∞,2}(λ).
  - Supported by numerics in §2.
  - It is a genuine conjecture in the source, so the repository does not overstate it.
- Singhal's thesis "Distribution of sandpile groups of directed and undirected bipartite graphs" (eScholarship 3f60f3nf). It exists per the search snippet; Conjecture 3.1.3 was not checked (UNVERIFIED).

### 3. Prior work
- **D. Singhal**, "Distribution of Sandpile groups of random bipartite graphs", arXiv:2607.10056v1 (11 Jul 2026). OPENED (PDF, grepped).
  - Theorem 1.4 covers odd p.
  - Theorem 1.6 gives the rank distribution for all p, including p=2.
  - For p=2, the abstract says the computed moments "match those of the conjectured distribution. However, these moments do not uniquely determine a distribution."
  - So p=2 was open as of July 2026. The repository's attribution ("Singhal proved the odd prime case and the 2-rank law") is **correct**.
- FKSW Theorem 1.10: families of distributions with the same moments, including ν_b. OPENED (abstract and contents).
- **D. Singhal**, directed bipartite case, arXiv:2606.10214 (OPENED, abstract): all p, directed, a different model.
- **S. Koplewitz**, "Sandpile Groups of Random Bipartite Graphs", arXiv:1705.07519 (OPENED, abstract): p-rank and the α = 1/p threshold.
- Mészáros 1806.03736 §8 (OPENED): the fixed-parity method that PROOF.md cites as "Mészáros, Section 8". The citation is accurate.
- No later proof of the p=2 case found:
  - arXiv listing for "sandpile group" through 12 Dec 2026;
  - WebSearch (extended), which reports p=2 still open.
  - A GitHub repository of the conjecture's authors with numerics is cited in PROOF.md; I did not open it.

### 4. Method
This is the natural route: Singhal's restricted moments, kept refined by degree parity, plus Mészáros-style determinacy on each rank parity. FKSW themselves explain why plain moments fail. The idea of conditioning on parity is the standard fix from Mészáros §8, so the novelty is in carrying it out inside Singhal's restricted-moment computation. The claim appears new; the method is close to published work.

---

## R004 — decorrelation after exact edge additions (secondary)

### 1. Claim
Observe the stopped graph at τ (as in R003), then after m_1, m_1+m_2, … further edges, with r fixed, Σm_j = o(n²) and min m_j → ∞. All observed primary cokernels are then asymptotically jointly independent of each other and of τ.

For a fixed gap m there is a dependence. Conditionally on nτ − log n lying in a bounded interval, with Z_j = #Hom(sandpile module, F_p): E Z_0 Z_m → 4 + 2(p−1)p^{−m}.

### 2. Source
Self-posed; no source problem.

### 3. Prior work
- Van Peski, "Reflecting Poisson walks and dynamical universality in p-adic random matrix theory", arXiv:2312.11702 (OPENED, abstract): dynamics for matrix products, not graph processes.
- Lvov, "A random walk on the category of finite abelian p-groups", arXiv:2408.06492 (OPENED, abstract): a Cohen–Lenstra Markov chain from conditioning on submatrices.
- Lee 2201.09572 (OPENED, abstract): a sufficient condition for cok(A) and cok(A+B_n) to become independent (Haar, non-symmetric).

None treats the sandpile group along the Erdős–Rényi process or the edge-gap needed for decorrelation.

### 4. Method
The R003 machinery combined with a resampling or coupling of the future edges. It looks new, but the search was light.

### Searches
- arXiv: `abs:cokernel AND abs:"rank-one"`; `abs:cokernel AND abs:perturbation AND abs:random`; `abs:cokernel AND abs:"random walk" AND abs:matrix`; `abs:"random graph process" AND abs:rank`.
- Van Peski and Mészáros author listings.

Confidence is low-medium because a dynamics paper phrased differently could exist.

---

## Repository notes: attribution and description issues
- `research/PRIOR-WORK.md` and window.md credit JLY correctly. Both **omit Shen arXiv:2609.01413**, which settles the analogous additive endpoint (nα − log n → ∞) for non-symmetric F_p matrices. They also omit Shen arXiv:2612.14187. Both should be cited as the closest "additive threshold" prior art, even though neither covers graphs.
- hitting.md should credit Mészáros arXiv:1806.03736 §8 (Lemmas 8.11–8.12, attributed there to Wood) for the parity-corrected 2-adic law ν used for adjacency at p=2. At present it cites only FKSW Theorem 1.10 for the moments.
- PROOF.md's descriptions of FKSW Conjecture 1.3, Singhal's results and Mészáros §8 match the sources.
- Nguyen–Wood 2210.08526 explicitly lists sparse random graphs as an open direction. This supports the claim that the sparse regime was unexplored before JLY; the repository does not mention it.
- There is no overlap with `solved/` or ``.

## Overall limits
- Proofs were not checked.
- Citation graphs of JLY, FKSW and Singhal were not available (Semantic Scholar is rate-limited; Google Scholar was not used).
- zbMATH and Crossref were not queried.
- Wood's ICM 2022 open-problem list was not opened.
- Very recent preprints (December 2026) may be missing from search indexes.
