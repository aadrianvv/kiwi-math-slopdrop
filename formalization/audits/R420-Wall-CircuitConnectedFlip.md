# Circuit-wall Lean replay

Partial progress on R420, not a proof of the whole ranked statement. Lean 4.35.0, single native verifier; no sorry, new axioms or unchecked evaluation. Each row gives the source SHA-256, native object SHA-256 and cold or incremental target time in seconds.

```tsv
module	source_sha256	olean_sha256	replay_seconds
KiwiLean.R420.SingleWallSplit	ed1097b4d0230969cfd5d01fae49b1185a13e2eafff8a25c0704d8d4868167b6	b7fd15489b40a637838531e2c2313609ec8c2449993005a4209b5d347abf6161	3.146
KiwiLean.R420.PositiveSupportPath	53ca9eec45b6f737020090f1689d38fddff9c82acbe23fd218df8d0847baa0be	3b8308910d3a3e747ac75e3254cedf6799cf267bea884f034521131005a3a9b2	2.825
KiwiLean.R420.CircuitConnectedFlip	03067a6cd203d7cad41f722c49ed40c44774a2d9d5cebccbe7e14f8a37514ca5	f8b632aec1dd18adeb9a4450bdf482368a430a81c6509e484a1d8d47719d7228	3.141
```
