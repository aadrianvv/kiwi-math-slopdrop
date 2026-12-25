# Circuit-wall Lean replay

Partial progress on R420, not a proof of the whole ranked statement. Lean 4.35.0, single native verifier; no sorry, new axioms or unchecked evaluation. Each row gives the source SHA-256, native object SHA-256 and cold or incremental target time in seconds.

```tsv
module	source_sha256	olean_sha256	replay_seconds
KiwiLean.R420.CircuitIndexPrediction	b5a80656ae1290382c005e898ac37ed91684c8019991e3f60db144d406bcdfad	513c69e94ef0eb27fd24a2583e1e046bb55c41f4cba5482117f044e36ee1c3af	2.438
KiwiLean.R420.CircuitSparkFrame	2527376f22098598b67d7f4ee0f2abcbd69deb8cd78ddfcf57c96c2d1ed00653	7a1fc3a1108240e2bff647c9508982bd194076b54843683583174fed1adaff89	3.431
KiwiLean.R420.CircuitPrimitiveIndices	e77d19555c4014655e17531f688bfc1b733a23380b90d23bbfae898c91a76d06	b0415364fdedaa869a31c41972e214de87aac529af49305a46f41ddd4e762a6a	7.013
```
