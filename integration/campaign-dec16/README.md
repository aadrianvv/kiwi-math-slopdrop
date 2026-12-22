# December 16–20 campaign integration

This work queue tracks the 1,710 candidate packages in the dated research campaign at commit `3354ebe13de0c252aa5e91e571d1fe92b492ba41`. The incumbent anchor ranks refer to **main at `571eec0e8145a80d891a1ed5501ad810d8a87c27`**, not the shifting live ranking. It is an editorial queue, not a list of established theorems or certified novelty. The 1,567 provisional placements and 143 other initial dispositions include companions, overlaps and items requiring further checks. Related distinct conclusions must not be mechanically merged. An `admitted` row maps its docket ID to a stable public result ID; only admitted rows are in the live ranking. The first reviewed batches use S0001 onwards. No formal verification is inferred from internal review.

Each publication batch should preserve prior proof paths and relative incumbent order, independently screen the exact claim and literature at the appropriate level, retain dependencies and computational checks, record the public ID here, and regenerate and validate the ranking, project pages and MSC subject navigation. Any scope changes, holds, duplicates or merged companions must be recorded before closing the queue.

The immutable referee tier and anchor columns preserve the initial placement review. Later editorial placement overrides carry an explicit reason. `incumbents.tsv` freezes the original order and metadata fingerprints; reviewed in-place updates must receive an explicit entry in `incumbent-upgrades.tsv`. The standard release check verifies every docket ID and its relation to the live ranking.

`sources.tsv` accounts for every one of the 3,646 files at the pinned dated campaign commit, keyed by source path, original Git blob and associated docket IDs. The release checker verifies imported-file source hashes and reports distinct published source coverage; source-file coverage is not a theorem count. Unimported files of an admitted package are not silently deemed reviewed.

[Date-stamped priority sweep of the first 54 packages](FRESHNESS-2026-12-22.md) and its [per-result search matrix](freshness-2026-12-22.tsv). These supplement the linked individual literature reports; absence of a match is not proof of global novelty.

## Timestamp evidence

[source-dates.tsv](source-dates.tsv) records first path appearance and first occurrence of the exact archived source blob on the pinned campaign ancestry, with Git author and committer UTC timestamps (second precision). For the original 831 ranked entries, [incumbent-dates.tsv](incumbent-dates.tsv) gives equivalent evidence on the original main ancestry. The latter is not a reconstruction of discovery time before the initial history-free release. [Ranked source-date crosswalk](ranked-source-dates.tsv) shows the archived source evidence for admitted S entries. These are recorded Git times, not guarantees of first public accessibility, earliest private proof, or priority; a later independently published overlap can have an earlier private draft.

## Final integration closeout

[Closeout and exact counts](CLOSEOUT.md) · [Per-source dispositions](source-dispositions.tsv). All 1,710 docket decisions are reconciled; held and superseded material remains on the pinned source.
