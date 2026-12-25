# Split-Specht physical three-block replay

Partial progress on S0047, not a proof of the whole ranked statement or of the whole small-first-four-rows case. Lean 4.35.0, single native verifier; no sorry, new axioms or unchecked evaluation. Each row gives the source SHA-256, native object SHA-256 and cold or incremental target time in seconds.

```tsv
module	source_sha256	olean_sha256	replay_seconds
KiwiLean.S0047.EnlargedTwistedTop	1fece4a8415e4f09da0911a1622576ca10d1abfcb1992cd02d70a340cec471fe	aeea3a3ed3da564da46f3029357e81a7762ff10b712715a9195a0571f4fae518	4.744
KiwiLean.S0047.EnlargedTwistedLowComplete	abf90ed6aa68ecd46d3e85182a72e5a6f21d2058b4ade2d2babb13fc87b06b8f	56e1fd64ba6880e40a36eb9bbf2a7f2121753e2417faa91771f5cd9c47f1093b	4.862
KiwiLean.S0047.EnlargedTwistedOddEdge	b2a739f1a1eb54b0ddf44788bbe7020d078f3de8d8f06461f638c1ba6962b4d6	7d438f609addaa5d6b7faf64e6a68a2d0f5e7e6b1887d7897da71d5df859ec13	5.404
KiwiLean.S0047.EnlargedTwistedLowActual	ede9055cf0edbf75a68ae9d3583892c3c2b456cc39396e6bb6432afc407f049c	12784b7a39675487d163479aa2126b7f0f2eff8f13b3c3602974631b541aeaf7	3.628
```
