# Split-Specht physical three-block replay

Partial progress on S0047, not a proof of the whole ranked statement or of the whole small-first-four-rows case. Lean 4.35.0, single native verifier; no sorry, new axioms or unchecked evaluation. Each row gives the source SHA-256, native object SHA-256 and cold or incremental target time in seconds.

```tsv
module	source_sha256	olean_sha256	replay_seconds
KiwiLean.S0047.EnlargedTwistedCutShape	e3325d72e372ed372360265a069bf481318e23e0c4fad1346decfc6a3df3548e	fa28a7642fd0db7225d0026a0e56813764bd341a748d602de67fe5bf4c3636a0	4.683
KiwiLean.S0047.EnlargedTwistedMiddle	a85bcaad9ce3f055a685a81e21ef2f80c70b855e79eb9b054180c4c9bb50916b	03841e4396f63eb3721c8f42ffe0687e6de54472b22e6e06105c8ef6608b3c7e	4.127
KiwiLean.S0047.EnlargedTwistedSlimUpper	37e83fe61e5d316c1ac8800a514a09bb416dc77b3c608da853e205620d6b88cd	d7e6e1418164132acba07f6a747c55e73d8740ae1a70dc7a1f83750802495ad4	3.424
```
