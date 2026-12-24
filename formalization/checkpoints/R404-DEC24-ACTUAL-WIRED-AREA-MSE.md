# #7: actual same-sample wired-area mean squared error

For the critical triangular lattice, the renormalized particle-minus-weighted-block sum now satisfies an arbitrarily small far-pair cost **uniformly** over the center, board and mesh, plus the near-pair cost of order δ^(43/24). The finite MSE is an expectation of the square in the original product law, not a resampling error or an independence assumption. The far bound uses the checked Harris/shield argument. Hypotheses include the critical disk/box one-arm prefactors and the explicitly stated room and center conditions on the board. The weights and limits of block means still have to be identified with the published critical area law.

Also includes a weak continuity-set proof for an actual block-to-rim crossing when the block and the disk have different centers, and exact moving-center geometry. This is not a full ranked R404 proof.

## Native validation
Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; the native strict runner used `-DwarningAsError=true --error=hasSorry`. The table records source and matching compiled object SHA-256, with dependencies checked by the runner.

| Module | Source | Compiled proof object |
|---|---|---|
| Dec24GPSSpatialJointArmPrice.lean | 87ed7ce6c4c2792bcbac34bdd7fc5ca8f4194d8c6e954824b57c75960d86af61 | 8802248004573a2820c4065aeac408367ccece8cb6f867757013aab1037d0ff2 |
| Dec24GPSGlobalCoarseKernel.lean | 8fb8ba55f0ed34e34dabdf747f4fba1c9850c774659fa01db7a116517687a53e | 7411a37ef6c52f73129fcca0c5c587aea629060e3f37303c0186826703e45da3 |
| Dec24GPSWiredSecondMoment.lean | 2cc9b40f26b3a57507e50c8cf8905481cc3a36b828d16030fd50b82af64aaf14 | 7c8e00ec0348a616835fd1924ae4e9187ac7628bab81ff6297dfb5656d8cdeb5 |
| Dec24GPSActualProbeDistance.lean | 95f0c4c66fa1f3dbe3aad4feed39bb11c8b70d017aeff22a64cb3aaaf449854c | 0b19e5590990dd3ba82bd5190aae89fb69061f5a89710d29c2e8869f9e13b68f |
| Dec24GPSWiredRealOffset.lean | 2c36e8b08cdf3825ab3d652cd75dda9e3e06fd9b206163c28b35a6b84cdf4741 | eea0461345bb72169a593f9a7b7a7c3559c4f50e84c65acec2f20cb23a231735 |
| Dec24GPSMovingWiredGeometry.lean | 38f4ae645d967a847003d72c28f7b87a7f8e29c409441329ea738eea312edafa | a58c479d7a16bbaaa5f6654caae8424e47825496c9cb8271cfa1314cf2c11636 |
| Dec24GPSObservedMeanSquare.lean | cbc8ee2498e754778caed8dce30f7090b2c7dcd0796d72e5613993866ed7041b | 48f970e88c3dbf6986188f5c8120af2eadab925a184bea6a3f1b8d6a9543663e |
| Dec24GPSUniformMixingKernel.lean | 5f3f0baf203f1dd8f740cc97ba1466d3b994a0a0349ab2e6a13165b41218226f | 246618b33a0590eb1af7b270522913f6901b1bad95a5f5a8e704dc31ac9c1259 |
| Dec24GPSActualObservedMSE.lean | 379354e698e7fd665b52d7ced65db0ee66f895edf5567c0ee98ce9ff8545c9e6 | 2cc5365ff4009db61645499fb6b7b0575bd0ef74bd90c489dff2a4e9b121f754 |
| Dec24GPSOffsetAnnulusRead.lean | fcaf89fa95253c43596865d2a82a119a309b16a2d678c6e8b007cbe5eac90c24 | 0ba9555a16ebadb67d115b08c8ff6e3930929fe4048627773135cc389c35abf5 |
