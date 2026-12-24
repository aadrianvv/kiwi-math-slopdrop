# Collection data and provenance

[Ranking](../RANKING.md) | [Catalog](../catalog.tsv) | [Additions](PLACEMENT.md) | [Manuscripts and checks](FILES.md) | [Editorial decisions](COMPARISON.md) | [Review ledger](../review/LEDGER.md)

## Reading the collection

A contribution is a ranked statement or group of statements. A catalog entry is a standalone contribution or an entire project. The combined release starts with 345 standalone contributions and 105 chapters across 17 projects. Two chapters on hybrid discrepancy use different sections of one manuscript.

- [ranking.tsv](ranking.tsv) drives the public ranking. The id column is the stable key. The public tables prefer the project chapter code, then a short wave, audit or research ID. The path and report columns are relative to the repository root.
- [project-order.tsv](project-order.tsv) ranks projects independently of chapter count. A project connects proofs that share methods or questions about one object. P16 covers two regimes of the same prime-support function. R031 and R033 are separate results with reciprocal links.
- A shelf describes where a manuscript is filed. Tiers describe the estimated significance of its claims. The optional origin and coverage columns record explicit classifications. Partial coverage is relative to the motivating problem, even when a particular claim is fully resolved. Unspecified entries require reading the scope notes. A project can contain partial results. A self-posed question can rank highly.
- A proof badge describes the method or Lean coverage. A ✓ opens the literature assessment for the result. A dash means there is no linked assessment. The review and report fields in the data preserve the separate proof verdict and report path. The page builder links the prior-work section of each report or the matching entry in the literature notes. The [computation register](computation-roles.tsv) documents the additional scripts and their roles. [Prior-work notes](../review/PRIOR-WORK.md) record earlier claims and changes of scope.

## December 2026 import

The original collection comes from commit `20be85c9a0e9e6b47c184e6e82b37381409c58fa`. The additional manuscripts come from `20ebe00c78675f5a0b2d9b1590d378f3c042030f`. GPT-6.2 and Astra 6.3 label the two campaigns. Individual authorship or model versions cannot be inferred from a campaign label.

[files.tsv](files.tsv) maps the 481 imported files back to their original paths and Git blob IDs. It covers 187 primary manuscripts, 223 supporting files and 71 programs. The original blob IDs predate local link and path rewrites. [links.tsv](links.tsv) tracks the current local links and line numbers in those manuscripts. The index builder regenerates this map after edits. The three old campaign indexes and nine files from withdrawn work are outside the active proof tree. R129 gives the notation it needs from the ordinary Hermite construction and credits prior work. The original private drafts remain excluded.

[fable.tsv](fable.tsv) records the historical comparison of the 188 additions. Its original estimates considered one insertion at a time. The unprefixed ranks, tie sizes, titles, tiers and paths follow the combined ranking. Use the root ranking for the current order. Historical review reports and editorial discussions may cite older ranks.

## Mathematical subjects

The [subject index](subjects/README.md) gives a separate mathematical browse
view and does not change the stored shelf or manuscript location. See
[classification rules](SUBJECTS.md) and [subject metadata](subjects.tsv).
The [tier indexes](tiers/README.md) retain the entire global order split
across manageable pages.

## Maintaining the indexes

Edit the ranking data, catalog and project order together when moving an entry. Preserve stable IDs. Use the stable key in report headers. To rebuild the public pages and check local references, run from the repository root

~~~bash
python3 review/tools/build_readme.py
python3 review/tools/build_ledger.py
python3 review/tools/check_links.py
python3 review/tools/check_release.py
~~~

For new verdicts, use the [review workflow](../review/README.md). Historical overlap and exclusion notes are retained even when a result leaves the ranking.

- [Campaign decision and timestamp provenance](campaign-dec16/README.md) records exact archived Git dates and scoped priority checks for the December 16–20 campaign.
