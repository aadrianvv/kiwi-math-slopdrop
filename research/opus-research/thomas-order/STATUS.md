# Thomas's conjecture for structures interpretable in (Q;<): STATUS

*AI-generated research draft (23 December 2026). Not peer reviewed.*

**State: in progress.** No theorem claimed yet.

## Target
T: every structure M with a first-order interpretation in (Q;<) has only finitely many reducts up to interdefinability
(= Aut(M) has finitely many closed supergroups in Sym(M)). Write E for the class of such structures; E is closed under reducts
(a formula over a reduct is a formula over M), under naming parameters and under passing to imaginary sorts.

## Literature
* arXiv:1810.05657, Section 10: "Let K_= be the class of all structures with a first-order interpretation over (N;=) ... Do the structures in K_= satisfy
  Thomas' conjecture?" The text of Section 10 asks this for K_= only; there is NO separately stated question for the ordered class there.
* arXiv:2507.16985 (JSL 2026), 1.3: proves the conjecture for the class S, a proper subclass of E.
* arXiv:1807.07102: rank 1 primitive NIP. arXiv:2107.02727 (J. Math. Log. 2026, Onshuus-Simon): finitely homogeneous rosy NIP structures are coordinatised by rank 1 sets.
* arXiv:2602.22181, Question 8.1: general conjecture still open (Feb 2026).
* Search 23 Dec 2026 (arXiv listings, OpenAlex citing works, Zenodo, web): nothing found that settles T.

## Plan
Only these parts of the stable proof use stability: 3.1 (stable embeddedness), 3.2-3.5 (pure fibres, matching, coordinatisation), 4.1, 4.3 (infinite type), 5.1.
Theorem B and 5.2 use only G = Aut(Q;<). So T follows if every H >= image of G has a tower whose fibres are finite or carry Sym, a dense linear or a dense circular order,
with the matching lemma and stable embeddedness. Tool replacing Morley rank: polynomial growth of traces (an n-set U sees at most c n^d conjugates of a relation).
Key observation: a dense linear order with a dense co-dense subset is NOT interpretable in (Q;<), so cuts are realised.

## Progress note 1 (23 Dec, after literature)
A complete argument for T seems available; being written up in PROOF.md. Ingredients, for H in E and G-sets with finite supports:
1. rank (Cherlin-Hrushovski/thorn) is bounded by support size; types over n points number O(n^d).
2. Lemma A: in any H-definable dense order some interval is a single G_A-orbit isomorphic to an interval of Q (hence no dense-codense splitting).
3. Pure sets of type Sym / linear / circular over s: N_b is dense in the pointwise stabiliser of acl(b)∩F (3.2 without stability; cuts are realised).
4. Matching lemma 3.3: linear case by continuity plus supports, Sym case as before (rank independence).
5. Rank 1 primitive sets: Simon arXiv:1807.07102 Section 6.3 plus Lemma A give exactly Sym and the four order types.
6. Coordinatisation: rank argument with a definable class of matched points (own proof; cf. Onshuus-Simon 3.3).
7. Stable embeddedness of tower levels: polynomial type count against 2^r independent local elements (finite type), 4.1 (infinite type).
8. Theorem B, 4.3, 5.2 as in ../thomas/PROOF.md.
