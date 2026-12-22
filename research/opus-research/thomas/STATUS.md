# Thomas's conjecture on reducts of homogeneous structures: STATUS

AI-generated research draft, not peer reviewed (22 Dec 2026).

**Source.** S. Thomas, *Reducts of the random graph*, JSL 56 (1991) 176–181
([link](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/reducts-of-the-random-graph/CACCC61310D1164F82FC166F55D3EE42)):
does every countable homogeneous structure in a finite relational language have only finitely many reducts up to interdefinability
(= finitely many closed supergroups of its automorphism group)?

**Verdict: full conjecture NOT SOLVED; PARTIAL result.** [PROOF.md](PROOF.md) contains a complete written proof of the stable case:

> Every countable stable structure homogeneous in a finite relational language has only finitely many reducts. The same holds for every
> omega-categorical omega-stable structure interpretable in (Q;<), in particular for every structure interpretable in (N;=).

This answers two questions of Bodirsky–Bodor (arXiv:1810.05657, Section 10). It is a finiteness proof; nothing is listed or counted.

**Literature check.** The general conjecture is listed as open in Cameron, "Around homogeneity" (arXiv:2602.22181), Question 8.1. Class results found:
monadically stable (Bodor, arXiv:2011.08793), the class S of slow unlabelled growth (arXiv:2507.16985), primitive NIP of rank 1 (Simon, arXiv:1807.07102). No published proof of the stable
case was found. Not checked in full text: Lachlan's 1996 survey "Stable finitely homogeneous structures"; Hrushovski 1989; the book of Cherlin and Hrushovski.

**Relation to the earlier notes** in `research/major-open-problems-2026-12-16/thomas/`. Those treat free amalgamation ages and explicit expansions, by normalising Ramsey-canonical
functions. That argument needs (a) free amalgamation, to embed neutral outside points over the anchors, and (b) vertices of the diagrams on which every overgroup acts. For structures
such as [N]^k or finite covers, overgroups need not act on the coordinates, so (b) fails; this is where that method stops. PROOF.md does not use any lemma from those notes. The earlier theorem for free amalgamation ages was read but not refereed here.

## Obstructions for the next step (unstable structures interpretable in (Q;<))
* Canonical functions alone do not reduce to a good normal form: the map (x1,x2) -> (x1, M+x2) on [Q]^2 has an image whose induced structure is not homogeneous (its age is that of two independent orders).
* Sections 1 and 2 of PROOF.md hold without stability. The missing parts are: (1) a coordinatisation, for arbitrary reducts, by fibres that are finite or carry one of the five reducts of a dense order;
  (2) a version of Lemma 4.1 where one ordered fibre can define cuts in another one without algebraicity; (3) Lemma 3.1 (extension of partial maps over an infinite definable set), whose proof uses Morley rank.
* For structures with the independence property nothing here applies: there is no analogue of G with small point stabilisers and Theorem B.

## Files
* `PROOF.md` — the proof.
* `check_theoremB.py` — sanity check of the factorisation steps of Theorem B on random data (`python3 check_theoremB.py`; expected: six lines ending "all of bounded support", no assertion error; a few seconds).
