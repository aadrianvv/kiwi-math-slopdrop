# Prior-work pass on the combined top 20 (12 December 2026)

**What this is.** A literature and novelty read of the first 20 rows of the proposed combined
ranking (public `research-integration` at `b786aba`), plus results that share a file tree with
them. Nineteen of the twenty were December research drafts, read at public
`work-research` commit `20ebe00`. Related results were assessed together.

**What this is not.** No proof was read for correctness, no computation was replayed, and no
file here is a review report. Nothing in this folder has a row in [`LEDGER.md`](../../LEDGER.md).
A negative search is not a priority certificate.

**Status.** All 14 bundles are in: the 20 ranked rows and 20 further results read with them.

## Result by result

Rank and ID are those of the combined ranking. "Reader's verdict" records the assessment in the corresponding note.
"Campaign class" uses the `prior_work` vocabulary of
[`review/README.md`](../../README.md), applied to the claim as the ranking row states it.

| Rank | ID | Draft | Reader's verdict · confidence | Campaign class | Closest earlier work | What appears to be new | Notes |
|---:|---|---|---|---|---|---|---|
| 1 | P5a · R009 | `research/early/walks/logarithms.md` | NEW, CLOSE PRIOR ART · medium-high | NO-EARLIER-MATCH | Angel–Balka–Peres, arXiv:1407.2860 (upper bound n^(1/2+o(1)); lower bound c√n log n for the simple walk; Question 5.1) | The sharp powers of the logarithm, 3/2 for lattice walks and 3/4 for spread-out laws | [walks.md](walks.md) |
| 2= | R007 | `research/early/partitions/PROOF.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | Melczer–Michelen–Mukherjee, arXiv:2003.12872 (upper bounds with exponent 0.0033; Problems 15–16 ask for the exponents); Erdős–Richmond 1993 (lower bound) | The exponents, expressed through a Gaussian persistence constant, and asymptotic equivalents with positive constants | [partitions.md](partitions.md) |
| 2= | R011 | `research/early/acz/PROOF.md` | PARTLY KNOWN · medium-high | NEW-EXTENSION | Frankl–Rödl 1987 (t = 0, 1, as described by Alon–Lubetzky); Keevash–Sudakov 2006 (t = 2); Alon–Lubetzky, arXiv:math/0608173 (all t above an unspecified threshold, every n, with maximizers) | The intermediate range of t, the exact value for small ground sets, the equality cases for small t | [acz.md](acz.md) |
| 4= | R033 | `research/early/kac-iid/PROOF.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | Dembo–Poonen–Shao–Zeitouni, arXiv:math/0006113; Ghosal–Mukherjee, arXiv:2410.20714 (exponents only, with a subpolynomial factor) | A positive prefactor for non-Gaussian coefficients | [kac.md](kac.md) |
| 4= | R052 | `research/early/holes/valtr.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | Valtr, DCG 28 (2002), Theorems 2 and 3 (the plane and odd dimensions); he states the general case as a conjecture | Even dimensions | [valtr.md](valtr.md) |
| 6= | P4b · R024 | `research/early/fractional/IFBM.md` | NEW, CLOSE PRIOR ART · medium | NEW-EXTENSION | Molchan, arXiv:1806.04949, Prop. 1(a) (the non-strict inequality); Molchan, arXiv:2509.10265 (v1 September 2025 to v12 November 2026: a refutation of the hypothesis conditional on strict monotonicity) | Unconditional strictness and the estimate near 1/2 | [fbm.md](fbm.md) |
| 6= | P5d · R006 | `research/early/walks/universality.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | Angel–Balka–Peres §4 and Question 5.2; Angel–Balka–Máthé–Peres, arXiv:1504.04789, Theorem 1.7 and Question 1.8; Balka–Peres, arXiv:1406.2789, Question 1.10 | Existence of the walk exponent and its equality with the dimension of monotone restrictions of Brownian motion | [walks.md](walks.md) |
| 8 | P16a · R015 | `research/early/support/PROOF.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | Erdős 1970 (the Erdős–Straus endpoints); the erdosproblems.com page for problem 983 lists it as open, part (ii) with no recorded progress | The exponent on the polynomial scale | [erdos983.md](erdos983.md) |
| 9 | P4a · R020 | `research/early/fractional/FBM.md` | PARTLY KNOWN · high on the known part, medium on the rest | NEW-EXTENSION | Mönch, arXiv:2607.21374, Theorem B (the equivalent for H < 1/2); Aurzada–Guillotin-Plantard–Pène, arXiv:1606.00236, Theorem 12 (bounds for H > 1/2 that differ by a logarithmic factor) | The equivalent for H > 1/2 and the power-saving error | [fbm.md](fbm.md) |
| 10 | P6a · R012 | `research/early/extensions/entropy.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | McDiarmid–Penman–Iliopoulos, arXiv:1603.02901 (non-sharp constants, Conjectures 12–13) | Both extremal rates at every interior density | [linext.md](linext.md) |
| 11= | P5e · R008 | `research/early/walks/planar-upper.md` | NEW · medium | NO-EARLIER-MATCH | Balka–Peres Theorem 1.2 and Angel–Balka–Máthé–Peres Corollary 1.4 (the bound 1/2) and Theorem 1.7 (the bound 1/3) | Strict inequalities on both sides | [walks.md](walks.md) |
| 11= | P8a · R002 | `research/algebranew/window.md` | NEW, CLOSE PRIOR ART · medium | NEW-EXTENSION | Jung–Lee–Yu, arXiv:2603.12879 (Wood's law for edge probability c·log n/n with c > 1 on the complete graph; failure at c = 1, tied to connectivity) | The critical window with isolated vertices tracked; dense deterministic hosts | [sandpile.md](sandpile.md) |
| 13 | P10c · R016 | `research/early/ranks/ranks.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | Ben-Naim–Krapivsky, arXiv:1009.0239, and their survey arXiv:1306.2990 (the two scaling formulas, supported numerically; the miss in the origin problem reported numerically, with the cone value stated as a rigorous lower bound) | Proofs of both limits, and strictness of the gap | [ranks.md](ranks.md) |
| 14= | P15c · R065 | `research/early/netlower/general.md` | NEW, CLOSE PRIOR ART · medium | NEW-EXTENSION | Levin, arXiv:1505.06610 and arXiv:1505.04975 (admissible nets and sequences; for nets, some digital shift); Kaltenböck–Stockinger, arXiv:1708.03189 (every (0,m,s)-net is admissible) | Every fixed shift, every fixed quality parameter, and the near-sharp bound for arbitrary generating matrices | [nets.md](nets.md) |
| 14= | P10a · R014 | `research/early/laggard/laggard.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | ben-Avraham, Johnson, Monaco, Krapivsky, Redner, arXiv:cond-mat/0210501, Eq. (11) (heuristic leading coefficient 1) | A proved limiting constant between 1.422 and 1.449 | [ranks.md](ranks.md) |
| 16 | P7a · R023 | `research/early/deficit/PROOF.md` | NEW, CLOSE PRIOR ART · medium | NEW-EXTENSION | Bollobás–Nikiforov, arXiv:math/0405080, §4 (a lower bound for the limiting function and its limit at zero deficit); Potechin, arXiv:1412.1838 (the order of magnitude for deficits up to n^(2/3)) | The limiting function itself with its correction terms; the sharp constant for growing deficits | [books.md](books.md) |
| 17 | R042 | `research/early/cubespan/PROOF.md` | PARTLY KNOWN · medium to medium-high | NEW-EXTENSION | Odlyzko 1988 and Kahn–Komlós–Szemerédi 1995 (leading term for extra vertices up to a bounded distance from full dimension); Xie, arXiv:2609.29756, Theorem 7 (leading dependence term through n − 1); Irmatov, arXiv:2405.05082 (a disputed claim of the leading term on the whole range) | The explicit second and higher terms; a proved leading term for extra vertices in the last stretch up to n − 2 | [klo.md](klo.md) |
| 18= | P6c · R019 | `research/early/extensions/sparse.md` | PARTLY KNOWN · medium | NEW-EXTENSION | Fishburn–Trotter 1992, Theorem 2 (fewer than n comparable pairs); Fishburn, Order 16 (1999) (all counts up to 2n − 3, according to the zbMATH review Zbl 0968.06001; the paper itself was not opened) | Slopes above 2, and slope 2 with offset at least −2 | [linext.md](linext.md) |
| 18= | R031 | `research/early/kac/PROOF.md` | NEW, CLOSE PRIOR ART · medium | NO-EARLIER-MATCH | FitzGerald–Tribe–Zaboronski, arXiv:2107.14504 (sharp constants for the infinite power series and the stationary process; exponent only for finite polynomials); Poplavskyi–Schehr, arXiv:1806.11275, Eq. (3) (a heuristic prediction of the pure power law) | A proved prefactor for finite Gaussian polynomials | [kac.md](kac.md) |
| 20 | Wave 3.7 | `results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md` | KNOWN (same theorem in a record of the same day) · high on the overlap | unchanged: NO-EARLIER-MATCH with a later record, as in [`reports/wave-3-7.md`](../../reports/wave-3-7.md) | He, Zenodo 10.5281/zenodo.25038504 (created 10 December 2026, 08:01:57 UTC); McAllister, arXiv:2002.03257; McAllister–Moriarity, arXiv:1509.03680, Theorem 1.4 (dimension two) | Unchanged from the existing report | [ehrhart.md](ehrhart.md) |

### Results read with the top 20 (lighter pass)

| ID | Draft | Reader's verdict · confidence | Note |
|---|---|---|---|
| R010 | `research/early/walks/fine.md` | NEW · medium | Part of R009. Refutes a numerical conjecture of Mendonça, arXiv:1610.02709 |
| R013 | `research/early/ultra/limit.md` | NEW, CLOSE PRIOR ART · medium | Adhikari–Borga–Budzinski–Da Silva–Sénizergues, arXiv:2506.19123, name the adaptation to this model as possible future work |
| R056 | `research/early/ultra/ultra.md` | NEW, CLOSE PRIOR ART · medium | Pemantle–Peres, arXiv:1602.02207, §7, ask whether the exponent exists |
| R098 | `research/early/walks/oscillation.md` | NEW · medium-low | Light search only |
| R086 | `research/early/partitions/kostka.md` | NEW · medium | Answers the scale in Melczer–Michelen–Mukherjee's Question 17; the limit law stays open |
| R136 | `research/early/acz/weighted.md` | NEW, CLOSE PRIOR ART · low to medium | Extends R011 by the same method |
| R028, R026, R027 | `research/early/fractional/` (`arcsine.md`, `meander.md`, `wall.md`) | NEW, CLOSE PRIOR ART · low to medium | No rigorous earlier proof found. `meander.md` says a theorem of Aurzada–Buck–Kilian is wrong; that claim was not assessed |
| R147 | `research/early/support/near-full.md` | NEW · medium-low | A forum post of October 2025 poses the question |
| R018 | `research/early/extensions/polynomial.md` | NEW · medium-low | Depends on R012 |
| R003 | `research/algebranew/hitting.md` | NEW, CLOSE PRIOR ART · medium-low | The separate limit laws are known |
| R092 | `research/algebranew/PROOF.md` | NEW, CLOSE PRIOR ART · medium | The prime 2 case of Conjecture 1.3 of Fulman–Kaplan–Singhal–Warnaar, arXiv:2607.08607, which Singhal (arXiv:2607.10056) leaves open |
| R004 | `research/algebranew/refresh.md` | NEW · low to medium | Light search only |
| R017 | `research/early/ranks/rare.md` | NEW, CLOSE PRIOR ART · medium-low | Humbert–Raschel, arXiv:2411.17023, already have the exponential rate and bounds within a factor d² |
| R053 | `research/early/larcher/uniform.md` | NEW, CLOSE PRIOR ART · medium-low | Same method as Larcher–Pillichshammer, arXiv:1302.4251, for finite nets |
| R030, R032, R054 | `research/early/transitions/`, `patterns/`, `threshold/` | NEW, CLOSE PRIOR ART · low to medium | R054 sits in an area with two 2026 preprints (arXiv:2605.02652, arXiv:2609.20225) and is the most exposed to concurrent work |
| R001 | `research/ehrhart/PROOF.md` | NEW, CLOSE PRIOR ART · medium-low | The minimal-index case is implicit in He's record, as the draft says |

## What the pass changes

No top-20 row was found already proved in full by earlier work. Four rows claim more than is
new and need their statements or credit lines narrowed, and several prior-work notes omit a
close reference.

### Rows whose claim should be narrowed

1. **P4b · R024.** The draft opens with "We disprove…". Molchan's arXiv:2509.10265 has said since
   September 2025 that the hypothesis fails, conditionally on strict monotonicity. The claim to
   state is the unconditional strict inequality and the estimate near 1/2. The repository's own
   `integral-prior.md` already says this; the draft's opening and the ranking row do not.
2. **P6c · R019.** The theorem is stated for every slope. By the zbMATH review of Fishburn 1999,
   slopes below 2, and slope 2 with offset at most −3, are covered by exact earlier results. The
   draft cites Fishburn 1999 without separating old from new. Fishburn's paper should be opened
   before the row is reworded.
3. **R042.** The leading terms are earlier work (Kahn–Komlós–Szemerédi; Xie 2026). The claim to
   state is the higher-order terms and the last stretch of the range.
4. **P15c · R065.** Larcher's Open Problem 17 (arXiv:1407.2380) asks for the bound for all
   two-dimensional digital sequences in base 2, "or at least for a class". The result answers the
   second alternative. The general logarithmic-power conjecture concerns arbitrary point sets, and
   no published conjecture specific to all digital nets was found, so "the conjectured logarithmic
   power" needs that qualification. Wengiel, arXiv:2611.24934 (November 2026) claims non-linear
   point sets below the conjectured bound; if that stands, linearity is the essential hypothesis
   and the draft should say so.

### References to add to the prior-work notes

| Draft | Add |
|---|---|
| P5a · R009 | Mendonça–Freire, arXiv:2603.29047, and the 2020 paper of Mendonça–Schawe–Hartmann fit √n log n numerically for finite-variance walks, the simple walk included. Simulations cannot settle a power of a logarithm, but the drafts should address the disagreement with the claimed powers 3/2 and 3/4 |
| P5e · R008 | The bound 1/2 is Balka–Peres Theorem 1.2 (Angel–Balka–Máthé–Peres Corollary 1.4 for upper Minkowski dimension), not "Question 1.10", which is where the problem is posed |
| R011 | Frankl–Rödl 1987 and Sgall 1999; `research/PRIOR-WORK.md` has no row for this result. R011 contains Wave 36.3 and reuses its reductions, so the two should not be counted as separate contributions. Wave 36.3's header calls the problem self-posed; it is the 1989 conjecture |
| R007 | Pak–Robichaux 2025 and Balister–Donderwinkel–Groenland–Johnston–Scott 2025, which still describe the question as open; Pittel for the "dominated by its conjugate" event |
| R033, R031 | Poplavskyi–Schehr Eq. (3) and Schehr–Majumdar, arXiv:0803.4396, Eq. (56), as heuristic predictions of the pure power law; Gebert–Poplavskyi, arXiv:1905.03154; Feldheim–Feldheim–Mukherjee 2025 |
| R052 | Bárány–Károlyi, LNCS 2098 (2001); a line saying the 2019–2026 papers on holes in higher dimensions were checked |
| R015 | The site's own status for part (i) is still "open"; the notes say the site returns 403, which is no longer so. A draft by Guillabert and Camelo dated 5 December 2026 was reported by search snippets to overlap `sharp.md` and the threshold and crossover files; its repository returned 404 and it was not read |
| R002 | Shen, arXiv:2609.01413 (the parallel threshold for non-symmetric matrices over a finite field) |
| R003 | Mészáros, arXiv:1806.03736, §8, for the parity-corrected law at the prime 2 |
| R016, R014 | The source's own rigorous cone lower bound; the 2013 survey; Molchan, arXiv:2003.01550 |
| R065 | Kaltenböck–Stockinger 2018; Faure 1995 and Faure–Chaix 1996; Hofer, arXiv:2501.11362 |
| R023 | Erdős 1988 credits the near-extremal construction to a modification of an argument of Alon |
| R042 | Jain–Sah–Sawhney, arXiv:2010.06554, §1.1, on the earlier claim that Irmatov's preprint relies on; Jain–Sah–Sawhney, arXiv:2103.02467; Xie's v2 |
| Wave 3.7 | McAllister–Moriarity, arXiv:1509.03680, Theorem 1.4, for dimension two |

### How the sources state the problems

| Row | In the source it is |
|---|---|
| P5a, P5d, P5e | Questions (Angel–Balka–Peres Questions 5.1–5.2; Angel–Balka–Máthé–Peres Question 1.8; Balka–Peres Question 1.10) |
| R007 | A question (Melczer–Michelen–Mukherjee Problems 15–16; Pittel calls the rates "a fundamental question") |
| R011 | A conjecture, stated for every ground-set size (Ahlswede–Cai–Zhang 1989, p. 81) |
| R052 | A conjecture (Valtr 2002, after Theorem 2) |
| P4b | A hypothesis resting on numerical evidence (Molchan–Khokhlov 2002–2004) |
| P16a | An invitation to study a range (Erdős 1970, p. 144), not a conjecture |
| P6a, P6c | Questions (McDiarmid–Penman–Iliopoulos; Fishburn–Trotter 1992, §5) |
| P10c, P10a | Formulas from the physics literature, never posed as conjectures |
| P15c | An open problem with a weaker alternative (Larcher, Open Problem 17) |
| P7a | A question that Bollobás–Nikiforov attribute to Erdős; no numbered entry on erdosproblems.com covers it |
| R033, R031 | Not posed as a problem anywhere found; predicted heuristically in two physics papers |

## Questions for the owner

1. **Which cutoff applies to the December drafts.** The campaign's `PARALLEL-WORK` window ends
   at the collection's public release (10 December 2026, 07:26 UTC). The research drafts were
   committed on 11–12 December. A work made public between those dates is "later" by the
   existing rule but earlier than the draft it overlaps. The classes above use the drafts' own
   dates.
2. **Wave 3.7.** The reader rated the overlap with He's record as "known, concurrent". Under the
   decision of 12 December it stays a later record and the report is unchanged. The margin is 35
   minutes and the release time could not be checked from the shallow clones used here.

## Limits of this pass

- **Zenodo was not searched as the reviewer brief requires.** For most readers the Zenodo API
  refused requests; two reached Zenodo records through DataCite only. The walks reader did list
  about 4,600 titles of one author's December records, with some date windows cut off at the
  API's cap. The sweep of that author's records described in
  [`ZENODO-OVERLAPS.md`](../../ZENODO-OVERLAPS.md) has not been repeated for the 188 drafts.
- No reader had MathSciNet or Google Scholar; Semantic Scholar was rate-limited. Citation lists
  came mostly from OpenAlex and are incomplete.
- Several older papers were seen through reviews or later restatements only. Each bundle file
  marks which sources were opened.
- The coordinator has not re-opened the readers' sources. The table above relays their findings.
- Preprints of the last few days may not be indexed.
