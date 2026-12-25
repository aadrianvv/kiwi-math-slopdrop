# Circuit-wall Lean replay

Partial progress on R420, not a proof of the whole ranked statement. Lean 4.35.0, single native verifier; no sorry, new axioms or unchecked evaluation. Each row gives the source SHA-256, native object SHA-256 and cold or incremental target time in seconds.

```tsv
module	source_sha256	olean_sha256	replay_seconds
KiwiLean.R420.CircuitSegmentTransport	0d475dffd353aea4f274d54a7b09e917a4ec09beae520d3a6d57ab5132d7f30d	b3ca1a5b7e359d146641e6eaa6b6cdd566ff83a6d20ee43e09057b20924f69bb	4.686
KiwiLean.R420.CircuitSupportTransport	df29a585fa13e3f07b6237e7381bdc50a6ffdba608b1a64934f27f092075272d	2767f438663a65a2fc90d47c36b7802c0226204372267ef53855086d6c2bc69b	2.624
```
