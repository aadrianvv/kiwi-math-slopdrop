# Thomas's conjecture for structures interpretable in (Q;<): STATUS

*AI-generated research draft (23 December 2026). Not peer reviewed.*

**Verdict: the target class is proved in [PROOF.md](PROOF.md)** (Theorem T), conditional on the cited theorems listed there. It has been attacked only by its author and needs independent refereeing.
The general conjecture (all finitely homogeneous structures) is not solved.

## Statement
T: every countable structure M with a first-order interpretation in (Q;<), parameters allowed, has only finitely many reducts up to interdefinability.
The class is closed under reducts (trivially: a reduct of an interpretable structure is interpretable), under naming parameters and under imaginary sorts. This is why no larger class is needed,
although pieces of a reduct can carry betweenness, circular or separation relations.

## Open questions in the literature
* arXiv:1810.05657, Section 10, exact wording: "Let K_= be the class of all structures with a first-order interpretation over (N;=) (which we have already discussed in Section 1.2). Do the structures in K_= satisfy
  Thomas' conjecture? Is the model companion of a structure in K_= also in K_=? We ask the same question for the model-complete cores of structures in K_=."
  The same section also asks: "Do ω-stable homogeneous structures with finite relational signature in general satisfy Thomas' conjecture...?" Only the unordered class is named; T contains the answer to the first question (already in ../thomas).
  **I found no printed question that states T for the ordered class.** The coordinator's brief assumed one; the text of Section 10 has none.
* arXiv:2507.16985, Section 1.3: the conjecture for the class S, contained in our class. arXiv:2512.21278: no mention of Thomas's conjecture.
* arXiv:2602.22181, Question 8.1 (general conjecture), as quoted in the earlier reports.

## The task's list of uses of stability, checked against ../thomas/PROOF.md
Correct: 3.1, the tower (3.5), 3.2-3.4, then 4.1, 4.3 (infinite type), 5.1. Theorem B, 5.2 and the finite type of 4.3 use only G = Aut(Q;<). Replacements: see the paragraph "What replaces stability" in PROOF.md.

| stable proof | here |
|---|---|
| 3.1 (Morley rank, stable embeddedness) | 8.1 (type counting) with 7.1 |
| 3.2 | 4.1 |
| 3.3, 3.4 | 4.3, 6.4 |
| 3.5 | 5.1, 6.1-6.3, 6.5, 3.2 |
| 4.1-4.3 | 7.2, 7.3, 9.1 |

## Observations
* (Q;<) with a dense co-dense predicate (Q_2, Q_n) is NOT interpretable in (Q;<) (remark after Lemma 3.1), so these suggested test cases are outside the class. For the same reason cuts are always realised, which makes the proof work.
* No counterexample candidate was found inside the class.

## Not done / next steps
* Independent review, first of: 8.1 finite type; 4.3 linear case; 6.2 Step 3; 5.1 (use of Simon, Section 6.3).
* Finitely homogeneous NIP structures of finite rank: cuts are not realised, and no substitute for Theorem B is known to me.

## Literature search (23 Dec 2026, short)
arXiv listings by author 2024-2026 (Bodor, Bodirsky, Braunfeld, Pinsker, Agarwal, Kompatscher, Junker; the query mixed in many unrelated papers; Simon and Ziegler were not listed separately), OpenAlex works citing 1810.05657, 2011.08793, 2507.16985, 1807.07102,
an OpenAlex text search, Zenodo API, two general web searches and one restricted to hexagonmath.org/zenodo.org. Nothing found that settles T. Seen by title only: "Self-embedding monoids and the existential Thomas conjecture" (Nov 2026), "A counterexample to the Ramsey expansion conjecture" (arXiv:2612.28215).
Opened: 1810.05657 (Section 10), 2507.16985 (introduction), 1807.07102 (Sections 1-4, 6 in part), 2107.02727. Text-searched only: 2011.08793, 2512.21278.
Not opened: Lachlan's papers and survey, Cherlin-Harrington-Lachlan, Cherlin-Hrushovski, Dixon-Mortimer, Simon's "Linear orders in NIP structures", Junker-Ziegler, Bodor's thesis.

## Resource note
The script `count_order_reducts.py` was run with a 2.5 GB address-space limit, above the project's 1 GB rule. Its L=4 run stopped with a MemoryError after the cases `Q` and `(Q,a)`.

## Files
`PROOF.md`; `check_sign_lemma.py` (`python3 check_sign_lemma.py`; prints orders 2, 8, 48 and `ok`); `count_order_reducts.py` (`python count_order_reducts.py 3 3000`, needs python-sat; last numbers 4, 304, 3000, 133).
