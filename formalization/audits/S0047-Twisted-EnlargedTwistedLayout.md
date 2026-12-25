# Split-Specht physical three-block replay

Partial progress on S0047, not a proof of the whole ranked statement or of the whole small-first-four-rows case. Lean 4.35.0, single native verifier; no sorry, new axioms or unchecked evaluation. Each row gives the source SHA-256, native object SHA-256 and cold or incremental target time in seconds.

```tsv
module	source_sha256	olean_sha256	replay_seconds
KiwiLean.S0047.EnlargedTwistedBands	ccbe99e4d6138c40201e8a55023414424c4a4d9d921fc83a6be10e7fc15287aa	116c4a0481c708379a83d9f0ca8241e5b659deb419833c1a715510d74308ebcc	4.634
KiwiLean.S0047.EnlargedTwistedSlimHall	e08e87802b66f60cb473a7adfca312f59db68ece09f7647d3759be69e0782564	4ac1bbb2d5094ee36ada1f7c0a50c0a1a7018798488ee55d5550a6cfd0d350b6	1.709
KiwiLean.S0047.EnlargedTwistedLayout	1df9dc8e94246124dd11ba7ca88b7dae2c330b6d35072b2fc44fddb7efb8fea8	0b379920995b50481aa5ca72920370c08f6d23ac904c9eeebf740443d390d1aa	4.628
```
