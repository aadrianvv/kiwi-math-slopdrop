# S0047 depth-four high targets at source indices 10 and 12

The exact endpoint all_large_depth_four_high covers every degree n >= 65 whose prescribed parity index is 10 or 12 and positive arm radius, with at least five rows, first-three-row sum <= 2m-2 and first-four-row sum >= 2m+4. Both signed multiplicities are positive for the actual prescribed tableau. First four shapes reduce to one shape at m=10 and six shapes at m=12. The finite scalar certificate checks all 102 and 760 radius/fifth-row tuples, using exact ordered-demand Hall cuts and sharp concentrated tail mass. All six modules compiled natively with warnings as errors; substantive endpoints only use propext, Classical.choice, Quot.sound. The certificate uses decide +kernel, no native_decide/trustCompiler. This does not cover every target of the ranked entry.
39a2d016af3a4520e7d378dd4aa6bec4d987cd67ab6c1de1b86dbdb15a03823a  formalization/KiwiLean/S0047/EnlargedDepthFourNumerics.lean
6eb4f4ac88a33cdbe775c67ab99cd01b62c9e8798b1b9ff2532199d7a350aed8  formalization/KiwiLean/S0047/EnlargedDepthFourNumericsRest.lean
a6bbaae8cf5d17e4b408dd2bcdad2eb7c263b173bbb7c45961e4b10dab76c7b0  formalization/KiwiLean/S0047/EnlargedDepthFourAllocation.lean
8e9ae93a0dd6e0c1db9e5c678358019a072d738ed386b84d617796c7fda07727  formalization/KiwiLean/S0047/EnlargedDepthFourTarget.lean
26f4179f6e033cddb9a2ea51ae8101c9af531ecb6611e7f46992ce6f18fcb615  formalization/KiwiLean/S0047/EnlargedDepthFourComplete.lean
6146af2116d795c005eb146981f8de6c7ae297d6b2b97782fff47d3fa82cc568  formalization/KiwiLean/S0047/EnlargedDepthFourActual.lean
