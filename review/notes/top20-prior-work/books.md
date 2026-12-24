# Novelty audit: bundle "books" (Erdős–Rothschild / Erdős book problems near the Turán threshold)

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. Scope: novelty only. Proofs are assumed correct and were not checked.
OPENED means I read the abstract or the relevant text myself. UNVERIFIED means I am relying on memory, a search snippet or a secondary description.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R023 (lead) `research/early/deficit/PROOF.md` | NEW, CLOSE PRIOR ART | medium | Bollobás–Nikiforov 2005 §4 (Thm 7, Example 8, Thm 9); Potechin 2014 (arXiv 1412.1838); Erdős 1988 | BN asked for σ(c) and proved only σ(c) ≥ 1/(12c+6) and σ(c)→1/6 as c→0. I found no determination of σ(c), no O(1)/√n second term, and no sharp constant n/√(8f) beyond BN's range f < n^{2/5}. Potechin already has the order of magnitude up to f = n^{2/3} and the bipartite-core method. |
| R030 `research/early/transitions/PROOF.md` | NEW, CLOSE PRIOR ART | medium-low | Fox–Loh 2012 p.2 (the square-array asymptotic breaks down below power 1); Alon–Moitra–Sudakov 2013 (§2.2 constructions, Thm 3.9) | Fox–Loh only assert, without proof, that the BN asymptotic fails at some power n^{1-α}. I found no explicit constants, transition window or entropy exponents. The bipartite induced-matching bound improves AMS Thm 3.9 for r ≥ 5, and I found no later improvement among AMS's citers. |
| R032 `research/early/patterns/PROOF.md` | NEW, CLOSE PRIOR ART | low-medium | Same as R030, plus AMS Thm 3.9 (entropy method); Pippenger–Spencer; coded-caching / PDA literature | I found no variational (entropy-cone) formula for the normalized Erdős–Rothschild constant or for the positive-density induced-matching exponent. There is a real risk that the result exists in another vocabulary (PDAs, linear rank inequalities); see the repository's own NOVELTY.md. |
| R054 `research/early/threshold/PROOF.md` | NEW, CLOSE PRIOR ART | medium | Edwards / Khadžiivanov–Nikiforov (β > n/6); Edwards bound β ≥ 2m/n − n/3 (BN Cor. 2); BN Example 5; Li–Liu–Ning 2026 (arXiv 2609.20225, Ex. 3.11, Prop. 3.13); Chen–Ma–Wang 2026 (arXiv 2605.02652) | I found no statement β(n, n²/4+u) = n/6 + √u/3 + … anywhere. Close neighbours treat u = 1 (bk = ⌊n/6⌋+1), the triangle-count tradeoff near n/6 (CFS, CMW) and the J(a,b) family. Older EFR (1992, 1994) and Khadžiivanov–Nikiforov (1979) papers were not opened. |

Competing collection (`repos/solved/`): **I found no Erdős–Rothschild or booksize entry, so I found no overlap.** I ran a case-insensitive grep for "Rothschild" over the whole working tree (README, CONTENTS, HISTORY, results/, docs/) and got no hits. I also ran `git log --all -S Rothschild` and a commit-message grep for "rothschild|book". The only "book" hits are "Rather's book domination-root conjecture" (`docs/research-results/rather-book-domination-roots/`), which is about domination polynomials of book graphs and is unrelated, and `results/packing-bounded-codegree/`, which is also unrelated. The prompt says that collection has an Erdős–Rothschild book entry. I could not find one in the checkout (HEAD c9e46074). If it exists elsewhere, for example on another branch or in a newer version, it was not visible to me.

---

## R023 (LEAD): fixed linear edge deficit

### 1. Claim (scope as stated)
γ(n,c) is the minimum booksize over n-vertex graphs with every edge in a triangle and more than n²/4 − cn edges. For every fixed c > 0 the draft claims γ(n,c) = qn/2 − L√n + O_c(1). Here q is an explicit finite min–max over integers r ≤ 6c, and L > 0 only when q = 1/k with r = k(k+1) and c > k(k+1)(1/2 − 1/k). Consequences claimed:
- σ(c) = q/2;
- γ = n/6 + O(1) for 0 < c ≤ 2;
- γ = n/6 − √((c−2)n)/3 + O(1) for 2 < c ≤ 13/6;
- the limiting ratio first drops below 1/6 at c > 13/6.

The draft also claims γ(n,f) ~ n/(2√(2f)) for f → ∞ with f = o(n^{2/3}).

### 2. Source problem
- **Erdős, "Problems and results in combinatorial analysis and graph theory", Discrete Math. 72 (1988) 81–92, pp. 90–91.** https://users.renyi.hu/~p_erdos/1988-27.pdf. OPENED, text extracted.
  - Erdős states the Rothschild–Erdős problem for graphs with cn² edges, each in a triangle (h(n;c)). He proves that n²/4 − cn edges force an edge in c₁n triangles.
  - He says that this is best possible by "a slight modification of Noga Alon's proof" and sketches the square-array construction.
  - He then writes "It would perhaps be of interest to improve the estimates for h(n;c) and investigate what happens if c = c_n → 0."
  - He does **not** ask for an exact σ(c) in this text.
- **Bollobás & Nikiforov, "Books in graphs", European J. Combin. 26 (2005); arXiv math/0405080, §4.** OPENED.
  - They define γ(n,f) with the strict inequality m > n²/4 − f(n)n and set σ(c) = lim γ(n,c)/n. They write "Erdős asked how large σ(c) is."
  - Their citation is internally inconsistent: they write "[7], p. 91", but [7] is Erdős 1992 (Matematiche), while p. 91 matches [8], Erdős 1988.
  - Theorem 7 gives γ(n,f) > n/(12f+6), hence σ(c) ≥ 1/(12c+6). A modification of Example 4 gives lim_{c→0} σ(c) = 1/6.
  - Example 8 gives γ < n/(2√(2f)), and Theorem 9 gives the matching lower bound for f < n^{c}, c < 2/5. Corollary 10 is the n^c version.
- **erdosproblems.com.** OPENED via page HTML and the status database at github.com/teorth/erdosproblems, data/problems.yaml.
  - **#80** (Erdős–Rothschild, fixed density cn², each edge in a triangle) is **open**, last edited 7 April 2026. The forum adds Potechin and the [Er88], [Er92], [Er98] sources.
  - **#600** (e(n,r) increments, same setting) is **open**.
  - **#905** (n²/4 edges force a book of size n/6; Bollobás–Erdős conjecture; Edwards, Khadžiivanov–Nikiforov) is **proved (Lean)**.
  - **#1034** (Erdős–Faudree strengthening) is **disproved (Lean)** by Ma–Tang.
  - None of these entries is the linear-deficit σ(c) question. That question is not, as far as I found, a numbered erdosproblems entry. The draft correctly keeps #80 separate.

### 3. Prior results
- Erdős 1988 (OPENED): γ(n,c) ≥ c₁(c)n.
- Bollobás–Nikiforov 2005 (OPENED): σ(c) ≥ 1/(12c+6) and σ(c) → 1/6 as c → 0; sharp n/(2√(2f)) for 1 ≪ f < n^{2/5−ε}.
- Fox & Loh, "On a problem of Erdős and Rothschild on edges in triangles", Combinatorica 32 (2012) 619–628, arXiv 1106.0290 (OPENED, introduction).
  - Main result: h(n,c) = n^{O(1/log log n)} for c < 1/4.
  - On p. 2 they recount the near-1/4 history: "BN showed h(n,c) is asymptotically n/6 if f → 0".
  - They assert, without proof ("similar constructions, which we omit"), that h = O(n^{1/2−ε}) at f = n^{1−α} for some α. So the BN asymptotic breaks down below power 1.
- Potechin, "A note on a problem of Erdős and Rothschild", arXiv 1412.1838 (2014) (OPENED).
  - Theorem 1.3 / Corollary 1.4: γ(n,f) ≥ min{n/(50√f), n²/(2500f²), n/1000}.
  - Corollary 1.5: Θ(n^{1−c/2}) for f = Θ(n^c), c ≤ 2/3.
  - His proof sketch uses a high-degree bipartite core plus a count of the low-degree third vertices, which is the same strategy as R023 §2.
  - I could not tell whether it was ever published in a journal (OpenAlex lists only the arXiv version).
- OpenAlex citers of BN (37 works) and Fox–Loh (8 works) were listed and scanned by title (OPENED list). Besides Fox–Loh, Potechin and the books-vs-triangles line (Mubayi; CFS; Chen–Ma–Wang), no title addresses γ(n,f).
  - One 2026 Zenodo preprint, Henriksson, "Isolated triangles and logarithmic books in dense graphs", doi 10.5281/zenodo.24747689, 2 Dec 2026 (OPENED PDF), treats fixed density (#80) under a (6,3) hypothesis. It does not overlap.

**Found, not inferred:** I found no paper or preprint that determines σ(c) for any c > 0, gives the O(1) / √n terms, or proves the sharp constant n/√(8f) for 2/5 ≤ log f/log n < 2/3.

### 4. Method
- The ingredients are standard and largely credited by the draft:
  - BN's inequality (8) (Edwards/Khadžiivanov–Nikiforov counting);
  - Potechin's bipartite core;
  - rectangle constructions that generalize the BN/Erdős square array and the twelve-cell H_{4,t} of BN Example 4.
- The new part is the exact rectangle-covering optimisation (Q_r, the cyclic difference-set covering for k(k+1) < r < (k+1)²) and the reciprocal-case analysis that produces the √n term.
- Inference: given that BN explicitly posed σ(c) in 2005 and nobody has resolved it since, the full result would not be regarded as a routine consequence of known work. The extension of the sharp constant from n^{2/5} to n^{2/3} is more incremental, because Potechin already had the order there with the same core idea.

### Attribution checks on `deficit/PRIOR.md`
- Its descriptions of BN §4 (Thm 7, Example 8, Thm 9, eq. (8)), Fox–Loh p. 1–2 and Potechin Thm 1.3/Cor. 1.4–1.5 are accurate; I checked each against the text.
- Minor omission: Erdős 1988 credits the near-extremal construction to "a slight modification of Noga Alon's proof". The note presents the square array as Erdős's without this credit.
- The note's "asked for in BN §4" is accurate. BN in turn attribute the question to Erdős with the confused page reference described above. Erdős's own 1988 wording is a general request ("improve the estimates ... investigate c = c_n → 0"), not a specific question about σ(c). No overstatement as a "conjecture" was found.

### Searches run
- WebSearch, standard and extended:
  - "Erdős–Rothschild problem booksize every edge in a triangle n^2/4 - f(n) n";
  - "erdosproblems book triangles n/6 Edwards Khadziivanov Nikiforov";
  - "maximum edges booksize n/6 + h";
  - "booksize n^2/4 + q edges sqrt".
- arXiv API:
  - abs:Rothschild AND abs:triangle;
  - abs:booksize;
  - abs:"book number";
  - abs:books AND triangles AND edge (math.CO);
  - induced-matching queries.
- OpenAlex: cited-by lists for BN (W1968565007), Fox–Loh (W1994700616) and AMS (W2000842850).
- DataCite/Zenodo: "Rothschild triangle", "booksize", "Erdős–Rothschild book", "edges in triangles book".
- erdosproblems.com pages 80, 600, 716, 904, 905 and 1034, their forum threads, and the teorth status YAML.
- The Lean repository nyapicom/erdos80-books (README OPENED). It formalises the Fox–Loh answer to #80(i) and does not overlap.

### Limits
- Not opened:
  - Erdős 1992 (Matematiche) and Erdős 1998;
  - Khadžiivanov–Nikiforov 1979 (Russian);
  - Erdős–Faudree–Rousseau 1992/1994 (Discrete Math.);
  - Erdős 1962 (Project Euclid returned HTML).
- zbMATH review text was unavailable (licence block), and Semantic Scholar was not used.
- A negative search is not proof of novelty, and unindexed theses or Chinese-language work may exist.

---

## R030 (secondary): first transitions

### 1. Claim
For f → ∞, γ(n,f) is asymptotic to:
- n/√(8f) for f ≪ n^{2/3};
- n/(4√f) for n^{2/3} ≪ f ≪ n^{3/4};
- n/√(32f) for n^{3/4} ≪ f ≪ n^{22/29}.

At f ≍ n^{2/3} the draft gives γ ~ z n^{2/3} through an explicit piecewise F(z) with infinitely many pieces. It also claims γ = Ω(min{n/√f, (n/f)^{18/7}}) for 1 ≪ f ≪ n, and a bipartite induced-matching bound Ω(r^{7/11}N^{15/11}) for r ≥ 5, improving AMS Thm 3.9. ENTRYPY.md refinements are referenced but were not audited.

### 2. Source
Same as R023: BN §4 and Erdős 1988. Fox–Loh p. 2 is the source of the "breakdown below power 1" observation (OPENED).

### 3. Prior results
- BN, Potechin and Fox–Loh as above. Potechin's Ω((n/f)²) is the previous lower bound in the range f > n^{2/3}; the claimed (n/f)^{18/7} exponent improves it.
- **Alon, Moitra, Sudakov, "Nearly complete graphs decomposable into large induced matchings and their applications", JEMS 15 (2013), arXiv 1111.0253.** OPENED Thms 3.8–3.9.
  - Thm 3.9: a bipartite graph that can be covered by disjoint induced matchings of size r ≥ 3 misses Ω(r^{2/3}|U|^{2/3}|V|^{2/3}) pairs.
  - The proof uses three matched edges and a length-three path of missing pairs, as the draft says.
- OpenAlex lists 24 citers of AMS (titles scanned, OPENED list). The only one that could have been relevant is Fox–Huang–Sudakov 2016 (BLMS, "On graphs decomposable into induced matchings of linear sizes"), and it concerns linear-size matchings. Song & Cao, arXiv 2608.14695 (OPENED abstract), covers the ordered variant at matching size 2. Neither improves Thm 3.9's missing-pair bound.

### 4. Method
- The constructions adapt AMS §2.2 coordinate swaps and Rödl packing, both credited.
- The lower bounds combine the R023 core, a local Turán argument and Shannon-entropy submodularity in the style of AMS Thm 3.9.
- Inference: these are standard tools, but the specific constants and the transition structure are not in the literature I found.

### Attribution checks on `transitions/PRIOR.md`
Accurate as far as checked: the BN range 2/5, Potechin's order up to 2/3, Fox–Loh p. 2, and AMS §2.2 and Thm 3.9. The Song–Cao citation is real (OPENED).

### Limits
Lighter pass. I did not search the PDA / coded-caching literature independently; the repository's NOVELTY.md reports doing so.

---

## R032 (secondary): entropy formula for leading constants

### 1. Claim
Up to its one-sided limits, the normalized constant lim 8fγ²/n² for f = n^{a+o(1)} equals C(s), s = 3 − 2/a. Here C(s) is defined by an optimisation over almost-entropic vectors of finite "patterns", and the limit exists except at countably many powers.

The draft also claims:
- for fixed r, the positive-density packing exponent for induced r-matchings in bipartite graphs is N^{1+τ(I_r)+o(1)};
- there is a common vanishing threshold s_* with 1/e ≤ s_* ≤ 1/2, together with a finite-witness bound;
- with diagonal.md, C(s) = 1/R(s) (reciprocal integers).

The claim does not evaluate τ in general, does not settle the second critical window, and does not cover fixed density.

### 2–3. Source and prior results
Same sources as R030. AMS Thm 3.9 is the only published entropy treatment of the bipartite problem that I found. I found no characterisation of the Erdős–Rothschild constant or of dense induced-matching exponents via the entropy cone.

### 4. Method
Type-class realisation, the Pippenger–Spencer matching theorem and random sampling are standard. The two-way identification is the claimed novelty.

### Verdict caveats
- The repository's own NOVELTY.md flags formulations in another vocabulary as the main residual risk (linear rank inequalities, PDAs, strong edge colouring). I agree, and I did not independently search those literatures in depth.
- The note "PRIOR-WORK.md: Booksize ... marked matching extraction follows also from a stronger fractional coloring theorem" concedes that one step of diagonal.md is implied by known work. That is consistent with "close prior art", not with "partly known" for the main theorem.

---

## R054 (secondary): square-root law just above n²/4

### 1. Claim
For 0 < u = m − n²/4 = o(n²), β(n,m) = n/6 + √u/3 + O(1 + u^{3/2}/n²). Here β(n,m) is the minimum over all n-vertex, m-edge graphs of the maximum codegree; no triangle condition is imposed.

For u = o(n^{4/3}) the draft also gives an exact finite integer test, plus a parity corollary: for even n and even B, the maximum edge count at cap B is exactly n²/4 + 9h². The result depends on the repository's own stability classification (`regular/STABILITY.md`), which is not in this bundle.

### 2. Source
- β(n,m) is attributed to Erdős–Faudree–Rousseau (1994). BN state this (OPENED). I did not open EFR 1994: zbMATH confirms the title "Extremal problems and generalized degrees", 1994, but its review text was blocked.
- The n/6 threshold is erdosproblems #905, a Bollobás–Erdős conjecture proved by Edwards (unpublished) and Khadžiivanov–Nikiforov 1979 (OPENED site entry; status proved).
- Erdős 1962 (Illinois J. Math. 6) announced "bk ≥ n/6 + O(1)" without proof, as quoted by Li–Liu–Ning (OPENED). The 1962 paper itself was not opened.

### 3. Prior results
- Edwards bound β ≥ 2m/n − n/3 (BN Corollary 2, OPENED). It gives only n/6 + 2u/n.
- BN Example 5 (OPENED): n²/4 + 3 edges with booksize n/6 + 1.
- **Li, Liu, Ning, "The spectral Erdős book theorem: sharp bounds and stability", arXiv 2609.20225v2 (2026).** OPENED.
  - Example 3.11 defines J(a,b) exactly as R054 describes.
  - Prop. 3.13 gives unbalanced blow-ups with ⌊n²/4⌋ + 1 edges and bk = ⌊n/6⌋ + 1.
  - Their open problems (§5) concern spectral analogues and contain no √u law.
- **Conlon, Fox, Sudakov, "Books versus triangles at the extremal density", SIAM J. Discrete Math. 34 (2020), arXiv 1905.05312.** OPENED abstract. It treats the triangle count versus book number, not the edge count.
- **Chen, Ma, Wang, "Books versus triangles near the n/6 threshold", arXiv 2605.02652 (May 2026).** OPENED.
  - It proves the CFS conjecture t ≥ b²(n − 4b) for n/6 ≤ b ≤ (1/6+ε)n, with a prism-blow-up stability theorem.
  - It concerns the same neighbourhood of n/6 but optimises triangles at m ≥ n²/4, not edges at fixed booksize. It is the closest recent neighbour and is cited by R054.
- Mubayi, "Books vs triangles" (JGT 2011, arXiv 1002.1492), OPENED abstract. Not overlapping.
- Searches for an n/6 + c√q law, and for "Turán number of B_k with k linear in n just above n/6", found nothing. Results for ex(n, B_k) with fixed k (Miao–Liu–van Dam) and generalized Turán results (Hu, arXiv 2611.06753) are different problems.

### 4. Method
- The programs are exact quadratic programs over blow-up templates of known extremal graphs (prism, complement of icosahedron, 3×4 grid, J(a,b)). The proof depends on a stability classification.
- Certified quadratic identities are computer-checked (43 leaves).
- Inference: this is new as far as found, but it sits squarely in the active 2026 line (Chen–Ma–Wang, Li–Liu–Ning). Of the four results, this one is the most exposed to concurrent work.

### Attribution checks
- The threshold history in the draft and in books/PROOF.md is consistent with BN, LLN and erdosproblems #905.
- LLN cite EFR 1992 ("Extremal problems involving vertices and edges on odd cycles", Discrete Math. 101) as the place recording Edwards's lemma. R054 does not cite EFR 1992, and that paper (not opened) could contain near-threshold book results. This is a residual risk, not a found overlap.

### Limits
EFR 1992/1994, Khadžiivanov–Nikiforov 1979 and Erdős 1962/1969 were not opened.
