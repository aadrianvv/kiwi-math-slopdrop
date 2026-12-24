# Novelty audit, bundle `klo`: extra cube vertices in random sign spans, and rectangular dependence

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. This checks novelty only. No proof was checked.
Statement file: `research/early/cubespan/PROOF.md` (LEAD R042). Repository notes checked: `research/early/cubespan/PRIOR.md`, `research/early/cubespan/irmatov.md` and `research/PRIOR-WORK.md` (PRIOR-WORK.md has nothing specific to this topic beyond general disclaimers).

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R042, Thm 1 (extra pairs: E H to three exponential terms, P(H>0) to two terms, uniformly for r ≤ n−2) | PARTLY KNOWN | medium | Odlyzko 1988; Kahn–Komlós–Szemerédi 1995, Cor. 4(b); Irmatov arXiv:2405.05082 (claimed, disputed); Xie arXiv:2609.29756 Thm 3 | The leading term 4C(r,3)(3/4)^n is known for r ≤ n−C (KKS) and for r ≤ n−10n/ln n with error O((7/10)^n) (Odlyzko). Irmatov claims it through n−1 with error (5/8+o(1))^n, but that proof is disputed. No source found has the explicit (5/8)^n coefficient 16C(r,5)−48C(r,4), the expectation expansion, or a proved leading term for n−C < r ≤ n−2. |
| R042, Thm 2 (P(dependence) to four exponential terms with error (1/4+o(1))^n, for r ≤ n−1) | PARTLY KNOWN | medium-high | Xie arXiv:2609.29756 Thm 7; KKS Cor. 4(a); Arratia–DeSalvo arXiv:1105.2834 Conj. 1 (square case) | The leading term 2C(r,2)2^{-n} through n−1, with error O(2^{-n}e^{-cn}), is Xie's Thm 7 (Sept. 2026). The (3/8)^n, (5/16)^n and (35/128)^n terms for rectangular matrices were not found anywhere. They are the one-sided analogue of the Arratia–DeSalvo templates, which remain conjectural for square matrices. |

There is no overlap with the competing collection (`solved/`) or with `kiwi-main/`. A grep for Odlyzko, Kalai, Linial, Komlós, Tikhomirov, Irmatov and related terms found only unrelated hits.

## R042: `research/early/cubespan/PROOF.md`

### 1. The claim, with scope as stated

Let v_1,…,v_r be i.i.d. uniform in {±1}^n. Let H be the number of antipodal pairs of sign vectors in their real span other than ±v_i.

- **Theorem 1.** Uniformly for 1 ≤ r ≤ n−2:
  - E H = 4C(r,3)(3/4)^n + 16C(r,5)(5/8)^n + 64C(r,7)(35/64)^n + O((1/2+o(1))^n);
  - `P(H>0) = 4C(r,3)(3/4)^n + [16C(r,5) − 48C(r,4)]·(5/8)^n + O(n^15 (9/16)^n)`.

  The endpoint r = n−1 (the hyperplane case) is explicitly **not** proved.
- **Theorem 2.** Uniformly for 1 ≤ r ≤ n−1, P(v_1,…,v_r dependent) = Σ_{a=1}^{4} 2^{2a−1} C(r,2a) (C(2a,a)/4^a)^n + O((1/4+o(1))^n). The exponential bases are 1/2, 3/8, 5/16 and 35/128.
- The square case r = n is not addressed. The draft says it "remains open here".

### 2. Source problem

- **Kanter–Sompolinsky question, Kalai–Linial conjecture, Odlyzko.** Kanter and Sompolinsky (Phys. Rev. A 35 (1987)) raised the question from associative memory. Kalai and Linial conjectured, as reported in Odlyzko's paper, that the probability of an extra ±1 vector is dominated by the three-vector event, with value 4C(p,3)(3/4)^n, for p up to n−1. Odlyzko, "On subspaces spanned by random selections of ±1 vectors", J. Combin. Theory Ser. A 47 (1988) 124–133, DOI 10.1016/0097-3165(88)90046-5, proved this for p ≤ n − 10n/ln n with total error O((7/10)^n).
  - Odlyzko's own PDF (umn.edu) returned 503 or no data, and ScienceDirect returned 403. So the statement of Odlyzko's theorem is taken from Irmatov's restatement (arXiv:2405.05082v1, Thm 1.1, eq. (1.1)–(1.3), OPENED) and Xie §1.3 (OPENED). The original is UNVERIFIED first-hand.
  - Irmatov's eq. (1.1) gives P3(p,n) = 4C(p,3)(3/4)^n + O(p^4 (5/8)^n). So the (5/8)^n scale of the next correction was already on record. An explicit coefficient was not.
- **Name and form of the conjecture.** Xie calls it the "Kalai–Linial–Odlyzko conjecture" and states it as: r = n−1 is the largest r with probability 1−o(1), and the failure probability is asymptotic to 4C(r,3)(3/4)^n (Xie §1.3, OPENED). The repository's wording "sharp Kalai–Linial–Odlyzko asymptotic" matches this usage. No overstatement found.
- **Rectangular dependence.** Kahn, Komlós and Szemerédi, "On the probability that a random ±1-matrix is singular", J. Amer. Math. Soc. 8 (1995) 223–240, DOI 10.1090/S0894-0347-1995-1260107-2.
  - Corollary 4(a): P(dependent) = (1+o(1)) 2C(r,2) 2^{-n} for r ≤ n−C.
  - Corollary 4(b): the sharp extra-vertex asymptotic for r ≤ n−C.
  - KKS conjectured that 4(a) holds through n−1.
  - The AMS PDF returned 403. These statements are taken from Xie §1.3 and §1.6 (OPENED, secondary). KKS itself is UNVERIFIED first-hand.

### 3. Best earlier results, and what overlaps

**Leading term of Theorem 1.**
- Odlyzko (1988): r ≤ n−10n/ln n, error (7/10)^n. Secondary, OPENED via Irmatov and Xie.
- KKS (1995), Cor. 4(b): r ≤ n−C. Secondary, OPENED via Xie. Xie's description gives only a (1+o(1)) form, with no explicit error.
- So for r ≤ n−C the leading term of P(H>0) is **known**. The new parts of Theorem 1 are:
  - (i) a proved leading term in the window n−C < r ≤ n−2;
  - (ii) the explicit second term `[16C(r,5) − 48C(r,4)]·(5/8)^n` with error `n^15 (9/16)^n`, uniformly in r;
  - (iii) the three-term expectation expansion of E H.
- I found none of (i)–(iii) in the literature.

**The disputed earlier claim (Irmatov).** A. A. Irmatov, "On linear-combinatorial problems associated with subspaces spanned by {±1}-vectors", arXiv:2405.05082v1 (8 May 2024; only v1 exists, OPENED).
- Theorem 1.2 claims P(p,n) = P3(p,n) + O((5/8+o(1))^n) for all p ≤ n−1. If correct, it would cover the leading term of Theorem 1 through n−2, and also the open endpoint n−1. It would not give the explicit (5/8)^n coefficient.
- Status as of 12 Dec 2026:
  - Not corrected or published as far as I found. arXiv lists only v1. Irmatov's arXiv author listing shows no later revision on this topic.
  - Xie (arXiv:2609.29756, §1.1 and §1.3, OPENED, v1 24 Sep 2026 and v2 20 Nov 2026) writes that "several issues in the argument remain unresolved, and we do not see how the current proof yields the stated asymptotic".
  - The proof also relies (Irmatov eq. (1.5)) on the square-case asymptotic P_n ~ (n−1)^2 2^{1−n} from Irmatov's own earlier claim. That claim is "Singularity of {±1}-matrices and asymptotics of the number of threshold functions", arXiv:2004.03400v3 (2021), also Doklady Math. 101 (2020) 247–249.
  - That earlier square-case claim was publicly doubted by Jain–Sah–Sawhney, "Singularity of discrete random matrices", GAFA 31 (2021), arXiv:2010.06554v2, §1.1 (OPENED). They write that experts reported "unresolved issues … that its author is aware of" and that a slight modification "would appear to give impossibly good error terms".
  - The square-case asymptotic itself has since been proved independently by Hu–Song–Wu (below). So one input of Irmatov's argument now holds, but the repository's specific objection to his Theorem 2.4, eq. (2.18), is unaffected.
- I confirmed that eq. (2.18) is printed as the repository says: |KSO(n,n+1) ∩ ⟨E_n⟩^{×n}_{≠0}| / 2^{n^2} ≤ n^2/2^{n−1} (Irmatov p. 7, OPENED). I did not check the repository's counterexample, since that is a proof question.
- Assessment: the claim is public, unrefuted in print, and doubted by an independent author. It should be disclosed, and it is, in PRIOR.md.

**Xie (2026).** Xinyuan Xie, "Boolean threshold functions, neuron capacity, and memory retrieval", arXiv:2609.29756 (v1 24 Sep 2026, v2 20 Nov 2026, OPENED; the two versions' text is identical apart from the header).
- Theorem 3 and Remark 4: for every r ≤ n−1, the extra-vertex failure probability is O(n^{-A}) for any fixed A. This is only polynomial, with no sharp leading term.
- Theorem 7: P(dependent) = 2C(r,2)2^{-n} + O(2^{-n}e^{-cn}) for 1 ≤ r ≤ n−1. This settles the KKS conjecture.

**Hu–Song–Wu (2026).** Xuanang Hu, Zeyan Song and Xinglong Wu, "Sharp singularity asymptotics for discrete random matrices", arXiv:2609.39463 (v1 30 Sep 2026, v2 16 Oct 2026, OPENED).
- They prove the square Rademacher conjecture P(singular) = (2+o(1))n^2 2^{-n}, with error O(n^{1+ε}2^{-n}).
- With Xie, this gives the leading dependence asymptotic for every r ≤ n.
- It contains no higher-order terms and no extra-vertex result. Its polynomial-scale error does not settle the r = n−1 KLO endpoint, my inference: at r = n−1 the expected number of extra vertices is ~2^n times a probability of order n^{1+ε}2^{-n}.

**Theorem 2 (four-term rectangular expansion).**
- The leading term is Xie's Theorem 7, which holds through n−1 with error 2^{-n}e^{-cn}. For r ≤ n−C it is KKS Cor. 4(a). So the leading term is a **known named part**.
- Theorem 2 strictly sharpens Xie's error. It adds the explicit (3/8)^n, (5/16)^n and (35/128)^n terms from minimal dependences of the form ±v_{i1} ± … ± v_{i2a} = 0, and gives error (1/4+o(1))^n.
- Arratia and DeSalvo, "On the singularity of random Bernoulli matrices – novel integer partitions and lower bound expansions", arXiv:1105.2834 (2011/2012, OPENED), Conjecture 1, list the square-matrix templates 11, 1111, 1^6, 1^8, 21111, … with rates 1/2, 3/8, 5/16, 35/128, 1/4, 63/256, … and prove only lower-bound expansions.
- KKS's introduction (quoted by Arratia–DeSalvo) already suggested the two-term square refinement P_n − 2C(n,2)^2 ... ~ ... (3/8)^n.
- The rectangular analogue, which has only one side and no left/right interaction, is easier. I found no paper that states or proves it beyond the leading term.

**Inputs and method.**
- **Tikhomirov's inversion of randomness.** K. Tikhomirov, "Singularity of random Bernoulli matrices", arXiv:1812.09016, versions v1–v4 exist (OPENED abstract), Ann. of Math. 191 (2020).
- **Jain–Sah–Sawhney, "Rank deficiency of random matrices".** arXiv:2103.02467, ECP 27 (2022) (OPENED). It proves P(corank M_n ≥ k) = (1/2+o(1))^{kn}, with a kernel argument after deleting rows of the same type as the draft's §1.
- **Remaining tools.** Compressible/incompressible decomposition, Littlewood–Offord/Sperner bounds and Bonferroni inclusion–exclusion are all standard.
- **Assessment (inference).** The method assembles standard tools. The (1/4+o(1))^n bound for large minimal dependences in n×(n−1) matrices, and its use to sum over an adjoined random vertex, are the specific new ingredients. Specialists would probably regard the Theorem 2 expansion as a natural but non-trivial strengthening of Xie and JSS. The two-term P(H>0) up to n−2 is a genuine extension past KKS's n−C range, but it falls short of the conjectured endpoint n−1.

### 4. Checking the repository's notes (PRIOR.md)

- **Correct and verified:**
  - Odlyzko range and DOI.
  - KKS Cor. 4 range n−C.
  - Irmatov Thm 1.2 claim and its (5/8) error.
  - Xie §1.3 doubting it.
  - Xie Thm 3, Remark 4 and Thm 7 as described.
  - Arratia–DeSalvo Conj. 1 as a square-case template list.
  - Hu–Song–Wu leading square asymptotic.
  - Voigt–Ziegler math/0308050 relating the hyperplane vertex count to singularity (OPENED abstract).
  - Tikhomirov v4 exists.
- **Missing:**
  - Jain–Sah–Sawhney GAFA (arXiv:2010.06554), §1.1, which already flagged Irmatov's earlier square/threshold-count claim (Doklady 2020; arXiv:2004.03400). Irmatov's 2024 span paper uses that claimed asymptotic as an input, eq. (1.5).
  - Jain–Sah–Sawhney, "Rank deficiency of random matrices" (arXiv:2103.02467), which Xie uses and whose kernel-after-row-deletion argument closely resembles the draft's §1.
  - Irmatov's eq. (1.1), which already records the (5/8)^n order of the next correction to P3. The draft's contribution there is the explicit coefficient and the extension of the range.
- **Version note:** PRIOR.md cites Xie v1. The current version is v2 (20 Nov 2026), with the same text.
- **Wording:** "Our proof is independent of it [Irmatov]" is a fair description. Claiming the leading term through n−2 as new should be qualified: it is proved here, but it is covered by Irmatov's (disputed) public claim, and by KKS for r ≤ n−C.

### Searches run

- **arXiv API:**
  - id lookups for 2609.29756, 2609.39463, 2405.05082, 2004.03400, 1105.2834, 1812.09016, math/0308050, 2103.02467, 2010.06554, 1904.10425, math/0411095;
  - author search "Irmatov";
  - abstract and title searches for "rank deficiency of random matrices", Kalai-Linial-Odlyzko, Kahn-Komlós-Szemerédi, Odlyzko + span/vectors, "sign vectors" + span, Rademacher + "linearly dependent", Bernoulli + rectangular + singular, and recent singularity asymptotics, sorted by date.
- **WebSearch (standard and extended):**
  - Odlyzko 1988 abstract;
  - "Kalai–Linial–Odlyzko conjecture" 2026;
  - the KKS Corollary 4 text;
  - follow-ups citing Xie.
- **Full texts read (pdftotext):** Xie v1 and v2, Irmatov 2405.05082v1, Hu–Song–Wu v2, Arratia–DeSalvo, JSS GAFA, JSS rank deficiency.
- **Local:** grep of `solved/` and `kiwi-main/` for related terms.

### Limits

- I could not open Odlyzko 1988 (503 or blocked) or KKS 1995 (403). Their statements rest on Irmatov's and Xie's restatements. Odlyzko may compute P3 more finely inside the paper. This is unlikely to change anything, since his total error is (7/10)^n.
- Google Scholar and Semantic Scholar citation lists were not used, so a citing paper from Oct–Dec 2026 could be missed.
- Not finding a match does not prove novelty.
