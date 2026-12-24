# S0004: bridge and endpoint verification evidence

The complete [105-module source, object and evidence manifest](S0004-FULL-CLOSURE.json) and [eight-theorem scope audit](../../replays/s0004-endpoint-audit.log) accompany the [exact ranked theorem](../../S0004-SCOPE.md). These are local strict Lean checks on the pinned Kiwi release, not a GitHub Actions run.

## Independent combined import and axiom query

The [independent query](S0004KernelEndpointAudit.lean) imports the actual Cartesian and directional modules. Lean 4.35.0, `-j1 -DwarningAsError=true --error=hasSorry`; exit 0. Query SHA-256 `6710f7e1d6b79a6d6dc7aaa1bcf4234ebf62e0cb1088a136dc4e30d31ab68159`; raw stdout SHA-256 `1cdc2397cd055241a9d38fd7726cc47119aacbc86fd8bfb4af870200d81acc93`.

```text
'AFEquality.alexandrov_fenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.chain_assignments_as_actual_mixedVolume' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.mixed_brunn_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.assignmentMass_logconcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.conditional_steiner_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.strict_physical_cluster' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.IID.iid_steiner' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.IID.iid_steiner_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.Chords.directional_equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.S0004.Global.planar_ellipse_convex_position' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Eight finite-to-global bridge modules

For each row, the source SHA, nonempty object SHA, log SHA, and hashes of direct imports matched its exit-0 receipt. Earlier failed diagnostics are not counted. These object hashes identify the examined build, not a portability promise across binaries.

|Module|Lean exit time (UTC, 23 Dec 2026)|Source SHA-256|Object SHA-256|Strict log SHA-256|
|---|---|---|---|---|
|[`S0004MixedBrunn`](S0004MixedBrunn.lean)|02:03:14|`e7dfb3fdbc57e73ab3533b7c4a532f02228b45c0fc8197daf8b25339099aa340`|`eed348927adda78328477305613295b2c8b98f3650a7c822f0256e62d5114720`|`983325b7122a3d01c35f40f92704684cc9dfe2bae0ba882cf2e37287ff6674f8`|
|[`S0004FibreComparison`](S0004FibreComparison.lean)|02:04:52|`d279278f7316c59b1c6fce525636a888e61c2e34992cf2aa58c37106083343e4`|`8ed2ff08103c680217c4f6d6601062c13c4c6b8998f4060f268c611b268c065c`|`00d206da3829afdb83298c29c98a884d84201fe99a48d0efee0ac7c3c86a39d4`|
|[`S0004SteinerFibre`](S0004SteinerFibre.lean)|02:07:09|`f5e3930908803b80b3c53d23d9bbd10f882cde0a3129184e7539ce3d24fc4df3`|`e4f58b33fb4b09f8625f19c9e9514e423bfcc0452c8f20c393b36b7fdb8d4bf5`|`a79fb118d3ccac5386747dc930a673483747432b8b2863999ea41630bd62d85f`|
|[`S0004StrictPhysical`](S0004StrictPhysical.lean)|02:08:00|`a5ea8a8160c295d1567bc0ebdc3cac1a673541e019f9358ccb8a971e5522c3ef`|`460aa180d797daac5363218a024d81fbb03aaa6054ca3f4081c1eda24333f63b`|`eda7358039d848ea960a71ddcbdb44333d985627871e31962055cc187d4ac326`|
|[`S0004ProbCartesianFrame`](S0004ProbCartesianFrame.lean)|02:08:54|`31e9c5f4f056abd71cfb3c6ee3b9f784483868b45d59581bf65c8aee374c7a70`|`db60b625fcebf667e972da10518bd44ce37456f33a1290b15a8ffae5a9b07d0b`|`97a8b27e2225830ccb4a025505cc3a2d9e9652e62db1d1c00cb10255686d3924`|
|[`S0004ProbEndpoint`](S0004ProbEndpoint.lean)|02:09:30|`814b430efe01bfcf1623137ac67ea015dae8830c9efbdc8158165fb498184c1a`|`62267eca94dd9d708676464f5f0d733cb599c342c51cfb6a07031f9a246fbc7c`|`db011f612ef6c56974d515139d13b4f59783bce90e8c136b3c469b0bc173c68d`|
|[`S0004ProbUnitDisk`](S0004ProbUnitDisk.lean)|02:09:35|`6d8affad9828990197a76308a985b5046e92ac9f3e1dccb4bcc856519f16dd8b`|`8089111bf0ca7bf851bc8eef23bdbf632bdf1976d9bb851c6f9fd14533dca5dd`|`2b8d42dc44e48e33a9b6bd28bc86d17d8307fca0cb1197399ba54d3ef232b3b1`|
|[`S0004ProbPlanarStatement`](S0004ProbPlanarStatement.lean)|02:09:40|`60e761fcaa5114352cfbe13bd863465cffe9bc3d397c43b2f1f8eb980ccf9e82`|`a5d454b2d5174a06ba35b440c322d84a93380b3fe803e003ae56ca69f3e449f4`|`c862b1c0ae3f80792cb565045f31dd70804a4ed3d2cd17b084758242d9566f29`|

The 20 historical sources that initially lacked their own source-hash receipts were strictly recompiled in isolation. All reproduced the exact bytes of the original objects used by the final theorem; the manifest labels these individual confirmations. The other 85 had source-matched strict exits already.
