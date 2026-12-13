# Novelty audit: bundle "nets" (lower bounds for the star discrepancy of digital nets and sequences)

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. Scope: novelty only. The proofs are assumed correct and were not checked.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R065 (lead), `research/early/netlower/general.md` | NEW, CLOSE PRIOR ART | medium | Levin, (t,s) sequences I and II (CRAS 2016; OJAC 2017), and the survey by Kaltenböck and Stockinger (UDT 2018). Also Faure (1995), Faure and Chaix (1996), Hofer (arXiv 2501.11362, JTNB 2026), and Larcher and Pillichshammer (metrical, arXiv 1302.4251). | Sharp lower bounds were known only for d-admissible nets and sequences (Levin), for named constructions, or for almost all matrices. No source found proves the sharp bound for every digital (t,m,s)-net or (t,d)-sequence of fixed t, or any bound near (log N)^{s-1} for every matrix choice. The method (box decomposition by first differing digit, digit blocks, rank conditions) is close to Levin's. |
| R053 (secondary), `research/early/larcher/uniform.md` | NEW, CLOSE PRIOR ART | medium-low | Larcher and Pillichshammer, "A metrical lower bound on the star discrepancy of digital sequences" (arXiv 1302.4251), which uses the same resonant-Walsh-function method but for infinite sequences. Also Larcher (2014), Theorem 2.8 (the matching upper bound). | No finite-net, random-matrix lower bound of order m^{d-1} log m was found. The uniform-in-(m, δ) form is a modest upgrade of the companion `digital.md` result. The method follows the Walsh-resonance approach of Larcher and Pillichshammer. |

No overlap found with the competing collection `repos/solved/` or with `repos/kiwi-main/`. I grepped both for digital net, generating matrix, (t,m,s), Larcher, Levin, star discrepancy and similar terms. The only discrepancy-related hit (`solved/results/steinerberger-greedy-fourier`) is about an unrelated one-dimensional greedy Fourier problem.

---

## R065 (lead): star discrepancy of every digital net up to doubly logarithmic factors

### 1. The claim, with its exact scope
Fix a prime power q and s ≥ 3. Let P be q^m digital points in [0,1)^s, with arbitrary generating matrices over F_q. Fixed digit bijections may differ at each position, and arbitrary fixed digital shifts are allowed. Let t be the least quality parameter of the first m digits. The claim is

q^m D*(P) ≫_{q,s} max(q^t, (m/(1+t)^2)^{s-1}).

Consequences claimed:
- (a) Every digital (t,m,s)-net with bounded t has q^m D* ≫ m^{s-1} = (log N)^{s-1}, which is sharp.
- (b) Every set of generating matrices gives q^m D* ≫ (m/(1+log m)^2)^{s-1}.
- (c) Via the usual (x_n, n/N) lifting, every digital sequence in dimension d ≥ 2 has N D_N* ≫ (log N/(log log N)^2)^d for infinitely many N, and every digital (t,d)-sequence with fixed t has N D_N* ≫ (log N)^d.

Stated limits: linear generators over one fixed finite field, with fixed (non-adaptive) digit bijections. The (log log N)^2 loss for arbitrary matrices remains open. The draft explicitly does not claim the primary form of Larcher's question (the full (log N)^2 for every binary 2-dimensional digital sequence).

### 2. Source problem
G. Larcher, "Discrepancy estimates for sequences: new results and open problems", in *Uniform Distribution and Quasi-Monte Carlo Methods* (Radon Series 15, De Gruyter, 2014), pp. 171–189. arXiv:1407.2380, DOI 10.1515/9783110317930.171. **OPENED** (full text).

Open Problem 17 (p. 14) reads: "Show that for all 2-dimensional digital sequences in base 2 we have D_N ≥ c (log N)^2/N for infinitely many N. Or, show this estimate at least for a certain class of such (low-discrepancy) sequences (e.g. for NUT sequences or finite-row sequences)." It is phrased as a request to "show", within a list of open problems. It is not labelled a conjecture.

The general conjecture is a different statement. It says N D* ≫ (log N)^{s-1} for all N-point sets and N D_N ≫ (log N)^s for all sequences. Chen calls it the "Great Open Problem", and it appears as conjecture (1.3) in Levin II and as Conjecture 1 in Pillichshammer (2019). It concerns **arbitrary** point sets and sequences, not specifically digital ones. I found no published source stating a separate conjecture for all digital nets in all dimensions. Larcher's OP17 (d = 2, base 2) is the digital-specific question on record.

Important new context (OPENED abstract and introduction): N. Wengiel, "Low Moments, Small Balls and Star Discrepancy", arXiv:2611.24934 (18 Nov 2026). It claims N-point sets with N D* = O((log N)^{d-1-1/16}) in every d ≥ 3, and sequences with O((log N)^{s-1/16}). It explicitly says this disproves conjecture (1.3) of Levin II. Its point sets are "randomized digital constructions" whose first coordinate is built by random affine splits at each node of the digit tree, so they are not linear digital nets. If correct (it is an unrefereed preprint), the general conjecture is false, and the restriction to linear digital nets becomes the essential content of R065. The repository's description of Wengiel's construction is accurate.

So the exponents are s-1 for nets and s (= d for d-dimensional sequences) for sequences. For digital objects these remain plausible conjectural sharp orders. For general point sets they are now claimed false.

### 3. Best earlier results
- **Levin, "On the lower bound of the discrepancy of (t,s) sequences: I"**, C. R. Math. Acad. Sci. Paris 354 (2016) 562–565, DOI 10.1016/j.crma.2016.02.011, arXiv:1505.06610. **OPENED** (full text). Theorem 1: for every *d-admissible* (t,m,s)-net (not necessarily digital), max over digital shifts w ∈ E_m^s of b^m D*(P ⊕ w) ≥ K m^{s-1}. Theorem 2 gives the analogue (log N)^s for d-admissible (t,s)-sequences, again for *some* shift and some index offset Q. Theorem 3 says that generalised Niederreiter sequences satisfy this.
- **Levin, "On the lower bound of the discrepancy of (t,s)-sequences: II"**, Online J. Anal. Comb. 12 (2017), DOI 10.61091/ojac-1203, arXiv:1505.04975. **OPENED**. The abstract gives inf_w sup_{N ≤ b^m} N D((x_n ⊕ w)) ≥ K m^s for Niederreiter–Xing sequences, with similar results for other explicit (t,s) sequences. These hold for *all* shifts. Corollaries 1–2 give the net version (exponent s-1, s ≥ 3), but they require d-admissibility plus a surjectivity (rank) condition (2.27) on prescribed digit blocks. Levin verifies these conditions for specific algebraic constructions. Corollary 2 is the nearest thing in the literature to §§1–3 of R065: blocks of digit positions, a rank condition, and a box chosen from a reference point's truncated digits. R065's contribution is to remove the admissibility and the rank hypothesis by conditioning on "marked" digits.
- **L. Kaltenböck and W. Stockinger, "On M. B. Levin's proofs for the exact lower discrepancy bounds of special sequences and point sets (a survey)"**, Unif. Distrib. Theory 13(2) (2018) 103–130, DOI 10.2478/udt-2018-0014, arXiv:1708.03189. **OPENED**.
  - Lemma 2.1: a point set is s-admissible if and only if it is a (0,m,s)-net. Hence **Levin I already gives, for every (0,m,s)-net, some digital shift with discrepancy ≫ m^{s-1}**.
  - Remark 2: (1,m,s)-nets need not be d-admissible for any d. Example: b copies of a (0,m-1,s)-net.
  - By my inference, digital nets with t ≥ 1 can fail admissibility: a nonzero input can sit arbitrarily close to the origin when prefix forms are dependent. So Levin does not cover general digital (t,m,s)-nets, and for t = 0 he covers only "some shift". R065's claim (any fixed shift, including the zero shift, any fixed t) extends both.
  - The repository notes do not cite this survey.
- **F. Pillichshammer, "Discrepancy of digital sequences: new results on a classical QMC topic"**, MCQMC 2018 Proceedings (Springer 2020), DOI 10.1007/978-3-030-43465-6_4, arXiv:1904.10346. **OPENED**. §3.2 states Levin's theorem for d-admissible (t,s)-sequences. It notes that Levin's results "only cover the important sub-class of admissible (t,s)-sequences", and it mentions Faure (1995) as the single earlier digital (0,2)-sequence lower bound. The repository's citation of §3.2 is accurate.
- **H. Faure, "Discrepancy lower bound in two dimensions"**, in MCQMC (Lecture Notes in Statistics 106, Springer 1995), pp. 198–204. **UNVERIFIED** (cited in Pillichshammer 2019 and Larcher 2014). It gives the (log N)^2 lower bound for one particular digital (0,2)-sequence.
- **H. Faure and H. Chaix, "Minoration de discrépance en dimension deux"**, Acta Arith. 76 (1996) 149–164, DOI 10.4064/aa-76-2-149-164. Existence confirmed on Crossref. Its content is **UNVERIFIED**: Levin II describes it as proving (1.3) for a class of (t,2)-sequences. This is a "class" answer in the sense of OP17 that predates Larcher's list.
- **R. Hofer, "Variants of the Littlewood conjecture, their connection to uniformly distributed sequences, and the exact order of the discrepancy of van der Corput–Kronecker-type sequences"**, arXiv:2501.11362 (Jan 2025), J. Théor. Nombres Bordeaux (2026), DOI 10.5802/jtnb.1369. **OPENED**. Theorem 1.10 gives N D_N = Ω(log^2 N) for 2-dimensional digital van der Corput–Kronecker sequences over F_p built from counterexamples to the X-adic Littlewood conjecture. The proof goes through Levin-style admissibility of a (D(θ),m,3)-net. This is another class answer for 2-dimensional digital sequences. The repository notes do not mention it.
- **G. Larcher and F. Pillichshammer**, "A metrical lower bound on the star discrepancy of digital sequences", Monatsh. Math. (2014), arXiv:1302.4251. **OPENED** (abstract and theorem list). For μ_s-almost all s-tuples of infinite matrices, D_N* ≥ c (log N)^s log log N infinitely often.
- **G. Larcher and F. Pillichshammer**, "Metrical lower bounds on the discrepancy of digital Kronecker-sequences", J. Number Theory (2014), DOI 10.1016/j.jnt.2013.08.010, arXiv:1302.5267. **OPENED** (abstract). The same bound for almost all digital Kronecker sequences.
- These metrical results are stronger than R065(b)/(c) for almost all matrices, but they say nothing about every matrix.
- General lower bounds for arbitrary point sets give only exponent (s-1)/2 + η_s:
  - Roth.
  - Bilyk, Lacey and Vagharshakyan, "On the small ball inequality in all dimensions", J. Funct. Anal. 254 (2008), DOI 10.1016/j.jfa.2007.09.010 (found on Crossref).
  - Bilyk and Lacey in d = 3, DOI 10.1215/00127094-2008-016.
  - Wengiel (2026, unrefereed) claims (log N)^{3/2} in d = 3 and (log N)^{d/2} up to log log factors for d ≥ 4.

  For s ≥ 3 these are far below R065(b)'s (log N)^{s-1}/(log log N)^{2(s-1)}.

Searches did not find any paper or preprint proving (i) the sharp bound for all digital (t,m,s)-nets or (t,d)-sequences with fixed t (without admissibility, for every shift), or (ii) any bound of order (log N)^{s-1-o(1)} for every choice of generating matrices.

### 4. Method
The ingredients are standard in this area: Levin's decomposition of anchored boxes by the first digit where a point differs from a reference point, digit-block selection with a rank condition, the (x_n, n/N) lifting for sequences, and Fourier integration over θ to impose the critical-volume constraint. The new ingredients are conditioning away a small space of linear relations (the "marked digits" with independence for any s marked digits), the multilinear mixed-difference bound (2)–(3), and the inclusion–exclusion identity giving a fixed-sign contribution F(a) at |a| = m+1. I would not call the result a routine consequence of known work. Removing admissibility has been described as the open point (Pillichshammer 2019). Still, an expert would see it as a direct strengthening of Levin's programme.

### Assessment
- Part (a), the sharp bound for every digital (t,m,s)-net and (t,d)-sequence with fixed t, for any fixed shift: no prior proof found.
  - Known sub-cases: (0,m,s)-nets for *some* shift (Levin I with the Kaltenböck–Stockinger Lemma 2.1); specific constructions for all shifts (Levin II); individual 2-dimensional sequences (Faure; Faure–Chaix; Hofer 2025/26).
  - Part (a) answers the "class" alternative in Larcher's OP17 for the class of all digital (t,2)-sequences with fixed t, in any prime-power base.
- Part (b)/(c), arbitrary matrices up to (log log N)^{2(s-1)}: no prior result found. The closest results are almost-sure (Larcher and Pillichshammer).
- Verdict **NEW, CLOSE PRIOR ART**, confidence **medium**. Two things lower the confidence. Faure–Chaix 1996 is only partly checked: I confirmed its existence, not its full scope. And the very recent arXiv stream (Oct–Dec 2026) was only partly searchable.

### Repository-notes check (`netlower/sources.md`, `PRIOR-WORK.md`)
- These citations are correct: Larcher OP17 on p. 14 with its DOI, Levin I and II with their DOIs and arXiv ids, Pillichshammer §3.2, Larcher–Pillichshammer 1302.4251, and Wengiel 2611.24934. The paraphrases of OP17 (primary plus "class" alternative) and of Wengiel are accurate.
- Missing from the notes:
  - Kaltenböck–Stockinger (2018). Its Lemma 2.1 shows that Levin I already covers every (0,m,s)-net up to a choice of shift. This should be stated, because it narrows the "new" part of the fixed-t claim for t = 0 to "every shift, including the unshifted net".
  - Faure (1995) and Faure–Chaix (1996).
  - Hofer (arXiv 2501.11362 / JTNB 2026), a 2025–26 class result for 2-dimensional digital sequences.
- The draft does not say that, per Wengiel, the general (non-digital) conjecture is claimed false. That fact sharpens why the linear digital restriction matters.
- `research/PRIOR-WORK.md` contains no entry for this topic (grep for larcher, digital, discrepancy and netlower returned nothing).
- Wording: the bundle prompt's phrase "the conjectured logarithmic power" is fine for digital nets as folklore, but Larcher's OP17 is phrased as a problem, not a conjecture. The general conjecture is about all point sets and is now disputed.

### Searches run
- arXiv API: author Levin (full list 2011–2020); title and abstract combinations of "discrepancy", "lower bound", "digital net", "digital sequence", "(t,s)"; ti:discrepancy+lower+bound sorted by date through Dec 2026.
- OpenAlex citing-works lists for Larcher 2014 (9 citers), Levin I (12), Levin II (12) and Larcher–Pillichshammer 1302.4251 (7).
- Crossref for Faure–Chaix and Bilyk–Lacey–Vagharshakyan.
- Web search (extended) for "lower bound star discrepancy all digital nets arbitrary generating matrices", "every two-dimensional digital sequence (log N)^2 Larcher open problem", "Levin admissible ... without admissibility", "(0,m,3)-nets (log N)^2".
- Full-text reads: Larcher 2014, Levin I, Levin II (statements), Pillichshammer 2019, Kaltenböck–Stockinger, Hofer 2025, Wengiel 2026 (introduction and §9.3–9.4).
- Not accessed: Faure (1995) and Faure–Chaix (1996) full texts; Dick–Pillichshammer book (2010) beyond what the surveys report; MathSciNet/zbMATH citation lists. A zbMATH citing-search of Levin's papers could still turn up a non-arXiv journal paper.

---

## R053 (secondary): uniform finite version of Larcher's Open Problem 2

### 1. Claim
Take independent uniform m × m matrices C_1, …, C_d over F_q (q prime, d ≥ 2) and form the digital net with N = q^m. There is B = B(q,d) > 0 such that simultaneously for all m ≥ 2 and 0 < δ < 1,

Pr{N D* ≥ δ B m^{d-1} log m} ≥ 1 - δ.

This builds on `larcher/digital.md`, where the same order holds with probability tending to one. The method is resonant Walsh functions and moment bounds on the number of resonant lines.

### 2. Source
Larcher (2014), Open Problem 2, p. 7 of arXiv:1407.2380. **OPENED**. It asks to show that for at least (1-δ)#M_d(m) tuples of m × m matrices, D_N ≥ δ B̃(d,q) (log N)^{d-1} log log N / N "for infinitely many N". It mirrors Theorem 2.8 (Larcher 1998), the matching upper bound with 1/δ.

The repository's remark that "for infinitely many N" is inconsistent with a fixed matrix size m is correct, since N = q^m is determined by m. Reading the problem as a finite-net statement as m grows is reasonable. With log m ≍ log log N, the claim is exactly the finite-net form of OP2.

### 3. Prior work
- Larcher–Pillichshammer (arXiv:1302.4251, **OPENED**) prove the analogous lower bound for almost all *infinite* digital sequences, (log N)^s log log N infinitely often. They use Walsh resonances and a Borel–Cantelli argument. That is a sequence (infinitely-many-N) statement, not a statement for random finite nets with fixed m.
- No finite-net or random-matrix lower bound was found in arXiv searches, in the citers of Larcher 2014 and Larcher–Pillichshammer on OpenAlex, or in web searches.
- Wengiel (2026) uses randomized digital constructions only for upper bounds.
- The repository's own note flags A. A. Illarionov (SPMJ 36 (2025/2026), DOI 10.1090/spmj/1886) as an unresolved priority risk for the *lattice* companion result, not for the digital models. I did not access it either.

### 4. Method
This is a standard Walsh/resonance framework (Larcher; Larcher–Pillichshammer) plus a K-th moment computation for counts of resonant lines. Moving from "probability tending to one" to "uniform in m and δ" is a technical strengthening.

### Verdict
**NEW, CLOSE PRIOR ART**, confidence **medium-low**. The close prior art is the Larcher–Pillichshammer metrical method for sequences. I gave this a lighter pass, as asked. I did not search Russian-language journals beyond abstracts.

### Repository-notes check (`larcher/sources.md`)
The citations of Larcher OP1–3, 1302.4251 and 1302.5267 are accurate in substance. They are correctly described as concerning infinitely many prefixes of one sequence.

---

## Limits of this audit
- A negative search is not proof of novelty.
- Coverage of Oct–Dec 2026 arXiv postings depends on the arXiv API's keyword matching. Wengiel's preprint shows that very recent, highly relevant work exists in this area.
- Faure–Chaix 1996 and Faure 1995 were not opened.
- MathSciNet was not available.
