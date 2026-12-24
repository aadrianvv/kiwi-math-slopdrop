# Novelty audit: bundle `valtr` (holes in k-convex point sets, even dimensions)

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. Scope: novelty only. Proofs were not checked.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R052 (LEAD), `research/early/holes/valtr.md`: k-convex sets in general position in R^d, d = 2m >= 4, contain n-holes | NEW, CLOSE PRIOR ART | medium | Valtr, DCG 28 (2002), Theorems 2 and 3 (plane and odd d >= 3); survey of Bárány and Károlyi (2001) | Valtr states the even-dimensional case as an open conjecture. None of the roughly 18 indexed papers citing him, and none of the 2019-2026 higher-dimensional hole papers, treat k-convex sets in even dimension. |
| Companion (secondary), `research/early/holes/nongeneric.md`: Valtr's Theorem 6 (no general position, closed hulls, union of l classes) in all d | NEW, CLOSE PRIOR ART | medium | Valtr (2002), Theorem 6 (d = 2 and odd d) | The new part is exactly the even dimensions. For odd d and d = 2 it is Valtr's theorem. Valtr derives Theorem 6 from Theorems 2 and 3 by a short greedy and iteration argument. |

## R052: Large holes in even-dimensional k-convex point sets

### 1. The claim
Fix d = 2m >= 4, k >= 0 and n. Let P be a sufficiently large finite set in general position in R^d (every set of at most d+1 points affinely independent). Suppose every simplex on d+1 points of P contains at most k further points of P. Then P contains an n-hole, that is, n points in convex position whose convex hull contains no other point of P. The file presents this as a completion of Valtr's conjecture. No explicit bound on N(d,k,n) is claimed, since the argument goes through iterated Ramsey. The companion file extends the result to Theorem 6 (see below).

### 2. Source problem (OPENED)
- P. Valtr, "A sufficient condition for the existence of large empty convex polygons", *Discrete Comput. Geom.* 28 (2002) 671-682, DOI 10.1007/s00454-002-2898-x. I read the full text of the KAM-DIMATIA preprint version (https://kam.mff.cuni.cz/kamserie/clanky/2002/s599.pdf, 16 pp.). I did not open the journal version because Springer redirects to a login, so journal page numbers are UNVERIFIED.
  - Abstract: "We show that for any k, n there is an N = N(k,n) such that any k-convex set of at least N points in general position in the plane contains an empty n-gon. We also prove an analogous statement in R^d for each odd d >= 3."
  - Directly after Theorem 2 (planar): "We conjecture that a statement analogous to Theorem 2 is true also in R^d for any d >= 2. Besides d = 2, we can prove it for all odd d >= 3 (see Theorem 3 below)." In d dimensions, k-convex means no simplex determined by d+1 points of P contains more than k points of P in its interior, with P in general position.
  - Theorem 3 covers odd d >= 3.
  - End of Section 3: every triangulation of a cyclic polytope in even dimension has the same number of simplices, "Therefore the above proof does not work if d is even."
  - Section 4: Valtr gives a second proof of Lemma 4, which "might have a generalization in even dimensions".
  - Section 5.3, Theorem 6: for d = 2 or odd d >= 3, any sets P = P_1 ∪ ... ∪ P_l in which the convex hull of any d+1 points of P_i contains at most k other points of P_i have an n-hole. General position is not assumed.
- So it is a genuine, explicitly stated conjecture, and the repository's wording is accurate. The repository's theorem numbering ("Theorem 2", "Theorem 6") matches the preprint. "Page 672" is plausible but UNVERIFIED.
- Secondary corroboration (OPENED): I. Bárány and G. Károlyi, "Problems and results around the Erdős-Szekeres convex polygon theorem", JCDCG 2000, LNCS 2098 (2001) 91-105, https://www.renyi.hu/~barany/cikkek/85.pdf. Theorem 14 gives the 3-space version. The survey adds "Similar results are proved also in every odd dimension [Valtr]" and "These arguments however cannot be extended to even dimensions" because every triangulation of an even-dimensional cyclic polytope has the same size.

### 3. Earlier and later results
What I found:
- Planar case and bounds: Valtr (2002), Theorem 2. G. Kun and G. Lippner, "Large empty convex polygons in k-convex sets", *Period. Math. Hungar.* 46 (2003) 81-88, DOI 10.1023/A:1025757808886 (metadata OPENED via Crossref) improve the planar bound. Planar only, as the repository says. The case k = 1 is due to Károlyi, Pach and Tóth, as cited in Valtr.
- Odd dimensions: Valtr (2002), Theorem 3. The case d = 3 is also in the Bárány-Károlyi survey.
- Citing literature (OPENED as lists):
  - OpenAlex lists 16 citing works and Semantic Scholar about 18. All are planar: Kun-Lippner; Nyklová; Károlyi-Lippner-Valtr "Empty convex polygons in almost convex sets" (2007); Valtr "Open caps and cups" (2007); Černý; Abel et al.; Bhattacharya-Das; Aichholzer et al. "On k-convex polygons" (2010/11) and "Holes in 2-convex point sets" (2018); Wei-Ding; Dumitrescu; Bisztriczky et al.; Hanslian's thesis abstract.
  - None treats R^d with d even.
- 2019-2026 papers on holes in higher dimensions, full text OPENED and searched for "k-convex", "sufficient condition" and citations of Valtr 2002:
  - B. Bukh, T.-W. Chao, R. Holzman, "On convex holes in d-dimensional point sets", arXiv:2007.08972, *Combin. Probab. Comput.* (2021), DOI 10.1017/S0963548321000195. It constructs large sets with no large holes and does not cite Valtr 2002.
  - D. Conlon, J. Lim, "Fixing a hole", arXiv:2108.07087, *DCG* (2023), DOI 10.1007/s00454-023-00561-6. It builds hole-free supersets and does not cite Valtr 2002.
  - M. Balko, M. Scheucher, P. Valtr, "Holes and islands in random point sets", arXiv:2003.00909, *Random Struct. Alg.* (2021). Random sets only, no k-convexity.
  - M. Balko, M. Scheucher, P. Valtr, "Tight bounds on the expected number of holes in random point sets", arXiv:2111.12533 (2022). Random sets only.
  - B. Bukh, Z. Dong, "Convex polytopes in restricted point sets in R^d", *Advances in Combinatorics* 2025:1, DOI 10.19086/aic.2025.1 (abstract OPENED). It concerns tightly packed sets and convex position, not holes in k-convex sets.
  - A. Dumitrescu, Cs. D. Tóth, arXiv:2205.03437 (abstract OPENED). Density-restricted sets in R^3, convex position only.
  - None of these touches the conjecture.
- Heule and Scheucher (empty hexagon, SAT) and the 2026 planar preprints arXiv:2606.08762 (Andričík et al.) and arXiv:2610.23553 (Nicolás) are planar and unrelated; the last two I OPENED (abstracts).
- The "k-convex" of M. Balko, S. Bhore, L. Martínez-Sandoval, P. Valtr, "On Erdős-Szekeres-type problems for k-convex point sets" (IWOCA 2019, LNCS, DOI 10.1007/978-3-030-25005-8_4; *Europ. J. Combin.* 89 (2020) 103157) is a different notion: a polygonization met by every line in at most k components. Metadata was OPENED via Crossref and the abstract via snippets only. The repository's description ("concerns polygonizations") is correct.
- Competing collection (`repos/solved/`) and older collection (`repos/kiwi-main/`): I grepped for "valtr", "k-convex", "empty convex" and "n-hole". There are no hits on this topic. The only hits are unrelated: lattice "deep holes" and a GB-set intrinsic-volume note. No overlap.

Inference: I found no publication or preprint that proves the even-dimensional case, a stronger statement, or a named part of it. The open status is consistent with the survey literature up to 2001 and with the absence of any later citing work in R^d.

### 4. Method
- The standard odd-dimensional argument compares two triangulations of a cyclic polytope with different numbers of simplices. Valtr and Bárány-Károlyi both note that this fails in even dimensions.
- The repository's argument uses a different idea. Two lexicographic triangulations ("first element + m consecutive pairs", and its reverse) together with Ramsey-homogeneous "which tuple positions determine an interior point" supports force the support to be the even positions {2,4,...,2m}. A second triangulation count on a derived cyclic sequence then gives a contradiction.
- The ingredients are standard: Ramsey extraction of cyclic sequences, canonical-type colourings of interior points, and the polynomial count C(s-m-1, m) of simplices in a triangulation of a cyclic polytope.
- Since Valtr explicitly could not do this case, the result would not be regarded as a routine consequence of known work. It is still an elementary Ramsey/triangulation argument in the same family as Valtr's.

### Searches run
- WebSearch (standard and extended):
  - "Valtr k-convex point sets empty convex polytopes holes higher dimensions even dimension conjecture"
  - "k-convex" "n-hole" "even dimension" Valtr conjecture proved
  - empty convex polytopes in R^d "every simplex" at most k points large hole
  - "k-convex" Valtr holes higher dimensions Kun Lippner
  - Brass-Moser-Pach research problems k-convex holes
  - large holes k-convex R^d cyclic polytope triangulations even dimensions 2024-2026
- arXiv API: abs:"k-convex" AND abs:hole (0 hits); abs:"empty convex" AND abs:"k-convex" (0 hits); holes + higher dimensions; author queries.
- OpenAlex: citations of W2090067893 (Valtr 2002); keyword searches "k-convex holes", "empty convex polytopes k-convex", "holes k-convex point sets dimension".
- Semantic Scholar: citation list of Valtr 2002 (one request, succeeded).
- Crossref: metadata for the Valtr, Kun-Lippner and Balko-Bhore-Martínez-Sandoval-Valtr DOIs.
- Full-text greps of the PDFs of arXiv 2007.08972, 2108.07087, 2003.00909, 2111.12533, 2606.08762 and 2610.23553, and of the Bárány-Károlyi survey.
- Local greps of `repos/solved/` and `repos/kiwi-main/`.

### Limits
- I could not access the Springer journal version, Google Scholar "cited by", or MathSciNet/zbMATH citation lists, so citation coverage relies on OpenAlex and Semantic Scholar.
- I could not access the Brass-Moser-Pach problem book text or Valtr's reference [10], the d-dimensional Bialostocki paper.
- A proof could exist in a thesis or a paper that does not cite Valtr 2002. I did not check the theses the repository mentions (Torra Clotet 2019; Nečada 2026). For Nečada I confirmed only the OpenAlex record: "Some variants of the Erdős-Szekeres theorem", 2026.

## Companion (secondary): extension of Valtr's Theorem 6, `research/early/holes/nongeneric.md`

1. **Claim.**
   - For all d >= 2 and every k and n, a sufficiently large P in R^d has an n-hole when the closed convex hull of any d+1 distinct points contains at most k other points. General position is not assumed.
   - The text says the proof "also allows a fixed finite number of classes", which is the union form of Theorem 6. That form is asserted in the prose and README but not in the displayed Claim.
2. **Source.** Valtr (2002), Section 5.3, Theorem 6 (OPENED). Valtr states it for d = 2 or odd d >= 3 and proves it in a few lines from Theorems 2 and 3, using greedy general-position extraction and iteration over the classes.
3. **Prior work.** Same searches as R052. Nothing beyond Valtr. The odd and planar cases are Valtr's. The even-dimensional case is new to the same extent as R052.
4. **Method.** Induction on dimension plus Ramsey-homogeneous labels, in the same style as R052. If R052 holds, the even-dimensional case of Theorem 6 should follow by Valtr's own reduction. So the companion adds little novelty beyond R052, apart from the self-contained treatment without general position.

## Flags
- Attribution: correct.
  - Valtr (2002) did state a conjecture, not merely a question.
  - The odd-dimensional and planar cases are his.
  - Kun-Lippner (2003) is planar.
  - The 2019 "k-convex" paper uses an unrelated notion.
- Missing from the repository's prior-work note:
  - The Bárány-Károlyi (2001) survey, which records the odd-dimensional case and the even-dimensional obstruction. It is worth citing.
  - The 2019-2026 higher-dimensional hole papers (Bukh-Chao-Holzman; Conlon-Lim; Balko-Scheucher-Valtr), which should be mentioned as checked and not overlapping.
- Overstatement: none found. The repository's "Theorem 6" numbering matches the preprint, and the "page 672" location is unverified.
- Overlap with the competing collection: none.
