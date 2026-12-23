# Referee report on research/opus-research/makai/PROOF.md

AI-generated review, not a human peer review. 23 December 2026. Nothing in the `makai` folder was edited.

| Part | Verdict |
|---|---|
| Reading of the definition and conjecture | **Correct**, checked against the 2013 and 2021 restatements. The 1993 paper itself was **not opened** (renyi.hu returned 403). |
| Certificate (7 sets in R^4, 17 triangles in R^6) | **Correct**, verified exactly with independent code |
| Product step and general statement | **Correct** |
| Priority | **No earlier counterexample or proof found** for k ≥ 2, d ≥ k+4. One cited source is no longer available (fix 2). |

No mathematical gap was found. The conjectured bound 2^{d−k} for (non-strict) k-antipodal sets of k-simplices is false for every k ≥ 2, d ≥ k+4.
The strict version is **not** disproved. The fixes in Section 6 concern wording and citations only.

## 1. Definition and conjecture

Sources read:

* arXiv:2103.13182v2, pp. 8–9 (three of its authors, Makai, Martini and Soltan, are named in the conjecture's history). S^k is "a finite set of k-simplices in R^d,
  with aff(∪ s_i^k) = R^d". It is "k-antipodal, or strictly k-antipodal, if for any i ≠ j … there are different parallel supporting hyperplanes
  H′, H″ of P^k := conv(∪ s_i^k) such that s_i^k ⊂ H′ and s_j^k ⊂ H″, or s_i^k = P^k ∩ H′ and s_j^k = P^k ∩ H″, respectively. [21, p. 187] formulated
  the conjecture that a k-antipodal set of k-simplices has at most 2^{d−k} elements." The case k = d−1 is called evident, "so we may suppose
  1 ≤ k ≤ d−2". Bárány and Soltan are credited there too.
* Bezdek–Deza–Ye problem collection (2013), Question 1: the same property for segments with bound 2^{d−1}, then "the word-for-word
  analogue" for k-simplices with bound 2^{d−k}, 1 ≤ k ≤ d−2.

Not read: the 1993 paper. Its robots.txt request already got 403, so no other route was tried. PROOF.md's quotation from p. 187 is therefore unconfirmed
here, but it agrees in content with the 2021 paraphrase.

Checks against the definition as printed:

* *Hyperplanes.* They support the hull of the whole union, are parallel and different, and each contains a whole simplex. All of this holds.
* *Extra condition.* The 2021 text also requires the union to span R^d affinely. PROOF.md does not mention this, but it holds: the 51 vertices span R^6, and
  products of spanning families span.
* *Simplices.* They are genuinely 2-dimensional, and distinct. Pairwise disjointness is automatic, because the two hyperplanes differ.
* *Nothing else is required.* There is no general position condition, and simplices need not be faces of P.
* *Which notion.* The conjecture is printed for the **non-strict** notion, which is the one refuted. Strict families are also k-antipodal, so the bound would apply to them
  too, but no strict counterexample is given.
* *Not a degenerate notion.* Choosing one point per simplex gives an antipodal point set, so at most 2^d simplices are possible. The authors state equality examples for
  exactly this notion (parallel k-faces of a cube). I see no easy larger family that they tacitly excluded.

## 2. Certificate

`check.py` parses PROOF.md and shares no code with verify.py. Run (z3 is needed only for the `lp` part):

    python3 check.py ../makai/PROOF.md        # exact rationals, standard library
    python3 check.py ../makai/PROOF.md lp     # adds the exact LP part

Results:

* All 21 functionals vanish on the directions of both of their sets. All 147 printed values are right. The values at p_i and p_j are the strict minimum and
  maximum. The smallest relative gap is 2.94·10⁻⁴.
* Any ε < 4.2999·10⁻⁶ is admissible. This is the exact threshold for keeping every vertex p_l + εv strictly inside, which suffices by convexity. I used half of it. The
  authors' 10⁻⁷ is also admissible.
* The 17 triangles are non-degenerate and distinct, have 51 distinct vertices, and span R^6. For all 136 pairs the two parallel supporting hyperplanes were checked at all 51 vertices.
* Without the given functionals: an exact rational LP finds a witness for **all 136 pairs**, and each witness was re-checked in Fractions.
* Negative control: changing one coefficient of f_56 by 1 makes the script fail. verify.py also runs and prints its OK line.

## 3. Products and the general statement

* **0(a) Shrinking** is correct. The same functionals work and the hull only gets smaller.
* **0(b) Products** is correct, including pairs with the same first factor: the second functional is used, it is constant on both sets, and all members lie between
  its two values. The new dimensions and codimensions add.
* **Section 2** is not literally a case of 0(b), because the faces of the square depend on i, but the direct argument given is right. For the same i, the coordinate
  a or b is constant on both sets, takes values 0 and 1, and lies in [0,1] on all 17 sets.
* **Section 3** is correct: 17^r·2^{t−4r} = (17/16)^r·2^t, with k−2r ≥ 0 and t−4r ≥ 0, and r ≥ 1 exactly when k ≥ 2 and t ≥ 4. The ratio is unbounded along k = 2r, t = 4r.

**Strictness.** The seven-set base family is itself strictly antipodal, since its inequalities are strict. The 17 triangles are not: for the triangles built in `check.py`,
120 of the 136 pairs have no strict witness (exact LP). The loss comes from the cube factor.

A small perturbation does not repair this at first order (sketch, not a full proof). For the two copies of A_i with a = 0 and a = 1, the only limiting witness is the coordinate a.
A strict perturbed witness would then need the first-order width of the family in that direction to be uniquely extremal at that member, and this would have to hold for
every member at once, which is contradictory. Second-order constructions, as used for acute sets, are not excluded.
**The strict version stays open: neither proved nor disproved here.**

## 4. Consistency with known results

* **Danzer–Grünbaum (k = 0).** No conflict: 17 ≤ 64.
* **k = d−1.** No conflict, codimension 1.
* **k = d−2.** The repository note bounds families in which *every* member has codimension 2. The base family mixes codimensions 2, 3 and 4, and the 17 triangles have
  codimension 4. I read that note but did not referee it, and PROOF.md does not depend on it.
* **k = 1, d = 3.** Theorem 4.1 of arXiv:2103.13182 gives at most 4 segments (antipodal) and at most 3 (strict). Csikós–Kiss–Swanepoel–de Wet, Theorem 1, classifies families of four
  segments under a *weaker* pointwise notion (any p ∈ A_i, q ∈ A_j are antipodal), and arXiv:2103.13182 (13)–(15) deduces from it that at most 4 are possible. The 2013
  collection credits Talata with an unpublished proof of the non-strict case. All of this fits the notion used in PROOF.md, and k = 1 is outside the new theorem.
* **A different conjecture of Makai and Martini**, k(d) = 2^{d−1} for families of arbitrarily large sets (Csikós et al., Definition 3), is not contradicted. The families here have at most
  (17/16)^{k/2}·2^{d−k} < 2^{d−1} members for k ≥ 2.
* **Conjecture III (whole affine flats)** is true for a short reason. A functional bounded on a flat is constant on it, so every witness vanishes on W, the sum of all direction spaces. Passing
  to R^d/W gives an antipodal point set with at most 2^{d−dim W} ≤ 2^{d−k} points. Compact simplices escape this because witnesses need not vanish on the other members' directions.

**Why Σ 2^{−codim} can exceed 1.** The volume proof bounds the number of sets by 2^d because ½(K + A_i) contains a half-size copy of K. Getting weight 2^{−codim} would need A_i to be
large compared with the sections of K parallel to it. Antipodality survives shrinking, so nothing forces that. I found no simpler conceptual reason. In the given example every member is
needed: removing any one of them, even the point, brings the sum down to at most 1. I did not search for a smaller example. One in R^3 with sum above 1 would also settle the open
codimension-three case for some k.

## 5. Priority

No earlier counterexample or proof for k ≥ 2 was found. Searched on 23 December 2026:

* arXiv API (six queries on antipodal simplices, segments, antipodality, k-antipodal, pairwise antipodal, Makai);
* OpenAlex text search, and all listed citations of the 1993 paper (9), of arXiv:2103.13182 (5) and of "Large antipodal families" (3), by title;
* Crossref (two queries), zbMATH Open (five queries), DataCite, Zenodo search;
* general web search, plus a web search restricted to hexagonmath.org and zenodo.org (hexagonmath's own search page was not used).

Nearby but different: Naszódi–Szilágyi–Weiner, *Higher rank antipodality* (arXiv:2307.16857), and later rank-k work, including a 2026 Zenodo preprint by T. B. Hughes; Barvinok–Lee–Novik on strictly
antipodal simplices spanned by disjoint subsets of a point set (arXiv:1203.6867).

**Zenodo 10.5281/zenodo.25037004** (version 25037005, "Antipodal affine flats reduce to one quotient") now returns 410 "Record deleted". Its tombstone is dated 18 December 2026, with reason
"spam" and note "User was blocked". I could not read it, so I cannot confirm what PROOF.md says it states.

Not reached: the 1993 paper; that Zenodo record; one Crossref query and one zbMATH query that returned no usable answer. MathSciNet and Google Scholar were not tried.

## 6. Suggested fixes (none affects correctness)

1. Section 0: mention the condition aff(∪ s_i) = R^d from the 2021 version, and that it holds here and under products.
2. Section 6 and "Not claimed": replace the citation of the deleted Zenodo record by the short quotient argument above, or say that the record was removed.
3. State prominently that the strict version is not disproved, and that the seven-set base family is strict while the 17 triangles are not.
4. "Known before": say that the k = 1, d = 3 result is available for both notions, and cite Theorem 4.1 of arXiv:2103.13182.
5. Ask a person to compare the quotation from p. 187 with the 1993 paper.

## 7. Not checked

* The 1993 text itself, and Danzer–Grünbaum and the k = 1, d = 3 proofs (used only for consistency).
* The repository's proof for k = d−2.
* The exploratory C++ programs and the numerical claims in STATUS.md.
* The full texts of the citing papers (titles only, apart from those quoted above).
