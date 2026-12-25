# Rough-board conformal kernel and simultaneous actual whole-hex room limits

`chart_kernel_hexes` (227-source native closure) takes any sequence of the actual pointed rough lattice boards with increasing conformal scale. It extracts one cofinal subsequence and one univalent disk map H normalized by H(0)=0 and H′(0)=1. On every strictly interior compact subdisk, whole-hex digitizations of every buffered room are squeezed between the corresponding buffered H-images on this same subsequence. Forward and inverse uniform controls are simultaneous; no smoothness of the limit boundary or common percolation coupling is assumed. The extra audit module prints the five constants/bounds defined in RingRoomRadii against its exact imported object. No critical crossing probability or boundary-contact continuity is claimed, and this is not a full R404 closure.

## Native audit

Pinned Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every endpoint printed only `[propext, Classical.choice, Quot.sound]` (or a subset) in a source- and dependency-bound clean replay; no new axioms or proof placeholders.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| RingHolomorphicLip | `19b6096a4a1ec0b6444bbf1ec06a41b55568e2f38f4147c7dfe7a82f471a3ae8` | `5a8a9a0b120bdaaef7fbcd0e3409f47efd9803e20f09ce90038bcb78d987addf` |
| RingCompactSelection | `d6f5458ab6cd9eb44e676f6cf0b231c92ac34fea36f71f70dfe4b2496d22bba0` | `29610db9c012c96ea788925d5d70f1ab95eed57983d0eef40bc6dee15e10201f` |
| RingJointCompactRooms | `1a6d0a5f98f8f4e6fcda8488fd0f276700996ab099efaa4862eb62cbe131b91d` | `90278adb81ee953526952430f413e9c9ae75011fd1fa9cb7b23b5538322df78e` |
| RingAnalyticGluing | `f84b6260123c8bbbf98fd9734d16bb6d213fb06aeca85469000fb2344d9450f6` | `2749edeee54671bd896de40dba1da1065036578184d59e1fbd32ce1a9fc5df4c` |
| RingNormalFamily | `65850f74bbf2e77213eca68e49443f9f7f0c0ef3ba8bf2543e946d417fd229fd` | `bd7b998b9be66ff7ad60412f3b659d17e34ad12b43411df5caeeb91012e2b410` |
| RingBufferedImages | `d74273ee88ed99a91f28fcf3160a72bf4bad21a560792f0aba05306457ca73ef` | `5de0b78b83fb75345e4c63eddcfa74881119f8763bcb271cea268e274d39cd38` |
| RingNoisyRooms | `4fa841b68fbc06e68095ca383305a3c3ba05aa0e7c2bcc4868183973168bd5bd` | `32f605201f6fe074622d7ecc508b134650857c320d76d6f6dfbbec59fea12b35` |
| RingPhysicalMesh | `8d55615124350e3f633d8a2435729f1ecd2b7815ed09ffa7615760b6a49c3775` | `f471ee410bcefbed1e8cf61f9200c098342eb31f2ffd52aad1f14fee6cd2358f` |
| RingLogDistortion | `82f3537c681395a87b3ea566f0085096e7fff8c175a861436952ff22f94de249` | `4e9b749e5b215614810abb35f35aaeffc3e0caf52873bb175f1d0aba6e622b99` |
| RingRoughChartGrowth | `ffea764122c8fa66a1434f553b84f7558ca4fb7435da39ca22d938585bf413d6` | `f396203cd68426f1d56519b347f21aea1977360973a507974534fa57ad110b38` |
| RingCoreRadii | `387189bc419a1f5437494d38c8c13a07b0cfdac658648374fe464443f869e7b7` | `0635e0aaa5b3f0d4bccc1c897279633860294b534e6ad40c9278e618d7b3337b` |
| RingNormalizedGrowth | `0a7a49c60205c816dcff195325b70d59f67db6fc80be38383eac19c1d51002d7` | `c7c0d93040b84d6fbd5001bfaeb260ee0f0c7c1f1b4173b3c362a411423e79d2` |
| RingBiLipschitzCore | `19598deb528f23278ef70e882aae98b4c3cbb5aec75e83d5a567c81c5cf605b7` | `d11d45c76a31a2fc3e21197ab46a50a517376cff00973ccc2160c630e3f8b607` |
| RingChartMap | `63f486873285db084f2b3f95367fa8dbcb7f51320719c9405f5eedf2cebeb656` | `39c4c61d8b89a8ee75494ca0afb77a174362f869668694602b678eff21dbdb27` |
| RingRoomRadii | `c9431577464f6b41bb295bbbdd049787d2549d10cb9dea761d0e0a438cd28733` | `1f58606550663df6d4d531544b2cd9e76a896ca80df53db7e75f7f57b3de4744` |
| RingRoomRadiiAudit | `3049b0873bcd0382e1be2b61690e1e8ac56372e479cd17b0388b58f04712b5e2` | `4899faf3d197da3c656a54d77b6c9cc8fe3487280ecec2bb7abb2333c79bfaa0` |
| RingChartControl | `8277894635f8e9ffeaaaaa2599f53fd0ca1e363f5c49034bb9e2fe766bb8cfad` | `c80573590c7b9e1a505c09d5e0ec5faf05a49bba5bd7bc8af77f3f87a4a9ad8e` |
| RingChartKernel | `1f9a057b7acbdc307660b6f02f602fcdf58dede8d967c02db4c8e8563e86b57c` | `59a0576506056f37e8933db8e4561936c9640b2ae68a4534013081da6dbbd351` |
| RingChartKernelHexes | `ff4a2a721cf41b3e6009094bb9d74513ada62f176ca4086996d7b99c47059254` | `e2715fe2d6e41cdce30812fb9a498e6d3650f985302e259d7fd6a8f987e73847` |
