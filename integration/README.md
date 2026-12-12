# Kiwi — combined release proposal 06

**12 December 2026** — [Combined README](../README.md) — [All 451 contributions](RANKING.md) — [17 projects](PROJECTS.md) — [Where the 188 additions go](PLACEMENT.md) — [What changed](COMPARISON.md) — [Fable comparison](fable.tsv)

The [repository README](../README.md) now displays the combined ranking, project order and review coverage. It leaves the root catalog, proofs, review ledger, Lean files and official ranking as they stood on [main at 20be85c](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/20be85c9a0e9e6b47c184e6e82b37381409c58fa). All new proof links point to the [frozen research snapshot](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research). The proof directories have yet to migrate.

## The catalog

Keep the seven existing fields. Group work sharing technical foundations into projects. Give each independently posed question its own proof directory when a common project would add little. Keep the 188 contribution IDs for the comparison, including the ones that share a catalog record.

| Collection | Original records retained | New records | Proposed catalog |
|---|---:|---:|---:|
| Multi-theorem projects | 3 | 14 | 17 |
| Externally posed results | 151 | 49 | 200 |
| Partial results | 42 | 41 | 83 |
| Self-posed follow-ups | 31 | 15 | 46 |
| Bijections and methods | 16 | 1 | 17 |
| **Total** | **243** | **120** | **363** |

The 346 standalone records each have one ranking row. The 17 projects have 105 ranking rows between them, including 23 existing groups, 80 in the new projects and two additions to P1 and P2. That gives 451 rows. These are editorial units. Several concern the same open question.

**Examples of the boundary.** Place the prime-power partition argument under P1 and the Panzer identities under P2. Keep the earlier five-point lattice result in its original location and cross-link P9. Keep the triangle-cover separation with R073, since it sharpens the same construction. R042 belongs in partials because the hyperplane case remains open. R046 belongs with external results on the distribution question, with credit to Li for the earlier regular-scale result. R074 restricts a proof method for Frankl's conjecture. The conjecture itself remains open.

## How to read the ranking

Ranks measure mathematical scope conditional on the proofs holding up. The top choices prioritize how much of a longstanding target is resolved, the improvement over the best credited earlier result, and whether an idea works beyond one example. A full classification can outrank a highly technical special case. A substantial partial result can outrank a complete solution of narrower scope. The first 45 rows give individual reasons.

**Selection and continuity.** T1 is a ten-entry reading list. T2 and T3 distinguish further leading results. T4 keeps the original flagship standard. T5–T14 preserve the meaning of Major, Strong and the remaining bands. The prior main ranking provides the baseline. Preserving each original band as a floor is an editorial policy. The first 97 places retain the decisions in proposal 03. Within T5–T14 we started from proposal 02 and reconsidered the relative scope of the entries. See the [placement decisions](COMPARISON.md).

**Ties.** Competition ranks apply throughout. Two entries at rank 2 are followed by rank 4. At most six entries may share any position, including in the research-only ranking. The largest current ties have five entries overall and three among the additions. Within a tie the order is for display only. Historical ranks from main and Fable remain as recorded. Compare [projects separately](PROJECTS.md) to avoid counting chapters as independent programs.

- **Campaign** records the source collection. The original release describes its proof work as primarily GPT-6.2. Astra 6.3 is the maintainer's label for the December research campaign. Neither label certifies the exact model used for an individual proof. Record verified model data separately if run logs become available. Subsequent repair, review and Lean authorship belong in their own histories.
- **Evidence** is separate from editorial rank. The current ledger has a report for each of the 266 existing contributions. The combined ranking retains 263 of them. The [three excluded entries](COMPARISON.md#unranked-entries) remain in the original review ledger. All 188 additions start as pending for the repository review and have no claimed Lean coverage. The status column in the data preserves earlier symbols as defined in the [original ranking](../RANKING.md).
- **IDs** use one visible code per contribution. Project chapters take their P codes. The data preserve stable research keys in the id column and chapter aliases in project_part. Use the id column to join tables.
- **Browsing** covers both campaigns. The [field pages](../README.md#results-by-field) include project chapters, methods, partials and follow-ups. Every [project](PROJECTS.md) has a chapter index. Project boundaries reflect a shared proof or linked questions about the same mathematical object. P16 covers two regimes of the same prime-support function. R031 and R033 remain separate with reciprocal links because the iid proof uses the Gaussian endpoint theorem.
- **Computation** follows the [original criteria](../README.md#reading-the-tables). The [additional register](computation-roles.tsv) records the scripts linked to each contribution with code, using the stable research keys. Badges describe the role of computation in the ranked claim. A supplementary script can support an additional example or an unranked extension. These preliminary assignments do not imply successful replay or a repository review.
- **Related claims** need distinct statements. For example, credit P5a with the sharp order and general transfer results, and P5b with the continuous examples and the prediction they contradict. P12a addresses pairing while P12b concerns the fluctuation law. During review, consolidate entries if their claimed differences prove illusory. Keep the old identifiers as aliases in that case.

## Release sequence

1. The initial comparison by ID is complete. The [comparison notes](COMPARISON.md) explain the project order and the latest decisions.
2. On the integration branch, import the selected source snapshot using the file map. Create project indexes and standalone proof folders, adjust links and replay commands, preserve source history, update the catalog, and regenerate the public indexes. Reconcile any further main changes before merging.
3. Leave the 12 private drafts out. They already have no catalog rows. Their overview row and dedicated section have been removed from the combined README and its generator. Preserve the old hash commitments through Git history, without publishing private content. Include all 188 current proposals regardless of the quarter of cited work. Keep attribution and overlap notes. The older withdrawals in the research history have no new ranking rows.
4. Before merge, check identifiers, catalog totals, links and runnable paths. Make sure the review tooling can display pending rows without inventing reports. Merge the collection with its pending status visible. Then start the full mathematical, prior-work and replay review on main, with corrections recorded by ID. Keep the separate Lean coverage register.

## Files for the decision

- [ranking.tsv](ranking.tsv) has the stable ID, competition rank, tie size, tier, title, campaign, old main rank, field, proposed shelf, catalog ID, local project part, review, status, proposed path, pinned source, report, selected related ID, scope and rationales for all of the first 45 and selected other entries, plus prior proposal and research-only comparison columns.
- [fable.tsv](fable.tsv) matches all 188 research IDs to Fable’s tiers, tied research ranks and estimated single-entry placements against main. The proposal 01 and 02 columns preserve the earlier orders. The current rank counts all 451 contributions. The research-only rank counts just the 188 additions, retaining ties. Each tie size includes the row itself. An equals sign after a Fable position marks a tie.
- [files.tsv](files.tsv) assigns every tracked research file an owner and a proposed destination with the Git blob ID. There are 187 distinct primary files because P15d and P15e use different sections of one file. Twelve archive paths refer to three research indexes and nine files from two superseded lines of work. These are unrelated to the 12 withheld private drafts. Keep this archive on the research branch or as pinned historical links, outside the active proof tree.
- [links.tsv](links.tsv) records proposed relative Markdown link rewrites for the migration. Historical method references use pinned URLs. Scripts, prose paths and heading anchors still need checks against the migrated tree.

## Rebuilding the overview

Run `python3 review/tools/build_readme.py` at the repository root. The combined README, detailed ranking, seven field pages and 17 project guides use [ranking.tsv](ranking.tsv) for contributions and [PROJECTS.md](PROJECTS.md) for project order. Until the migration, the original field and folder indexes still use the original catalog and ranking.
