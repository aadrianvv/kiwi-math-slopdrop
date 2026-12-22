# Mathematical subjects

[Browse the subject index](subjects/README.md) · [Global ranking](../RANKING.md)

The metadata in [subjects.tsv](subjects.tsv) is keyed by the stable contribution ID
(the underlying ranking ID, not a possibly changing project alias or rank).
It covers ranked standalone entries and project chapters separately.

Each row has one primary MSC2020 identifier, optional secondary identifiers
(space-separated), and a classification status. We select the primary according
to the result's main mathematical contribution. The originating paper's code
is evidence, but is not automatically inherited. Secondary codes represent
further mathematical content or substantial methods. Codes can be broad
(two digits), intermediate (three characters), or exact (five characters);
we abbreviate the published class headings such as 60-XX and 60Jxx to 60
and 60J in this catalogue.

- `assigned`: enough evidence to choose a primary subject.
- `tentative`: plausible but merits refinement.
- `unclassified`: neither a primary nor a secondary code has yet been assigned.

These labels do not measure correctness, novelty, or Lean verification.

## From MSC to fields

Our presentation fields are an original editorial grouping of MSC codes.
[msc-fields.tsv](msc-fields.tsv) maps every top-level MSC class to a field; an
exact five-character match wins over a three-character match which wins over
the two-digit default. The mapping can be split as the collection grows.
Each contribution counts once, in the field of its primary code, while
secondary fields are cross-listings. The old shelf/field paths are stable
storage locations and are not changed by classification.

Numeric overrides include additive representation functions (11B34),
sumsets (11B13/11P70), integer partition results (11P81–84), combinatorial
tilings (05B45/05B50) and random convex sets (52A22). Choose the principal
code with judgment: an arithmetic partition theorem belongs primarily to
number theory when an appropriate arithmetic code better captures the
claim, and purely deterministic integral geometry need not be classified
as stochastic geometry simply because a neighboring subject includes
random convex sets.

The [code register](msc2020-codes.txt) contains bare valid identifiers from
the [official MSC2020 PDF](https://msc2020.org/MSC_2020.pdf), published by
Mathematical Reviews and zbMATH, cross-checked against the code identifiers in
the [TIB MSC2020 SKOS serialisation](https://github.com/TIBHannover/MSC2020_SKOS).
It records the official printed edition's 6,603 distinct identifiers
(63 two-character, 534 three-character and 6,006 five-character identifiers);
it intentionally does not copy the subject descriptions.
The register alone retains the source's
[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/) terms.
The project's own classification judgments and grouping table are separate.
Unknown codes are rejected; update the reference register with an
authoritative MSC source if a corrected identifier is needed.

## Regeneration

From the repository root run `python3 review/tools/build_readme.py` to rebuild
all reading views and `python3 review/tools/check_release.py` to verify the
subject pages along with the other collection indexes. No proof file or
ranking entry is rewritten by the subject generator.
