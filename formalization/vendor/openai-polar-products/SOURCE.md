# Source: OpenAI's symmetric polar-product embedding

The Lean source in this directory is derived from [OpenAI, *Symplectic Balls in Symmetric Polar Products* (September 22, 2026)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Symplectic-Balls-in-Symmetric-Polar-Products-September-22-2026/README.md), at the immutable
repository commit [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6).
The upstream formalization catalogue [credits OpenAI](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml).
The vendor dependency is limited to [`OAI.SymmetricPolar.symmetric_polar_embedding`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/PolarApproximation.lean#L305) and its 24 original local
dependencies. None of `LowerBound.lean`, `UpperBound.lean`, `Main.lean`, the
full Mahler proof, or the rest of the OpenAI Lean package is needed here.

For R193, Kiwi uses this lower embedding at capacity `Real.pi` to prove the
reverse volume-product bound. The port is not a vendoring of the full width
result. Kiwi's authored adapters are outside this directory.

## License and changes

The original [Lean LICENSE](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/LICENSE) is preserved byte for
byte beside this file as [LICENSE](LICENSE). Its Git blob is
`261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64` (11,357 bytes, SHA-256
`c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`).
The local [NOTICE](NOTICE) identifies the source; it is not an upstream file.

The upstream toolchain is Lean 4.34.1. These sources keep their original
module names and are ported to Kiwi's existing Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Port alterations are identified
in modified-file notices and the per-file source-change ledger. The table
below records hashes of the original upstream sources, not of the ported
files. The local `OAIPolarProducts` library is opt-in through the R193
target; no OpenAI package dependency or default Lake build target is added.

## Original source manifest

The upstream files below are all under `lean/OAI/Geometry/PolarProducts/`.

| Path under this directory | Original source | Original Git blob |
| --- | --- | --- |
| `OAI/Geometry/PolarProducts/Model.lean` | [`Model.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/Model.lean) | `9cce72ffd69d1fc749b295f211f3298ba40a8230` |
| `OAI/Geometry/PolarProducts/Contraction.lean` | [`Contraction.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/Contraction.lean) | `e09a0c708c76ff62d70d2f1ab13b2eb88156576d` |
| `OAI/Geometry/PolarProducts/SmoothPaths.lean` | [`SmoothPaths.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/SmoothPaths.lean) | `f8a1243cf8854de4a363dce8f7f5f96eaa0267b3` |
| `OAI/Geometry/PolarProducts/LocalODE.lean` | [`LocalODE.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/LocalODE.lean) | `f087035940b94c8c5c031f0b438c56b93f97bed8` |
| `OAI/Geometry/PolarProducts/CompleteFlow.lean` | [`CompleteFlow.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/CompleteFlow.lean) | `668639922acce5dcdd0e6631a6a9ca28595f6392` |
| `OAI/Geometry/PolarProducts/SmoothFlow.lean` | [`SmoothFlow.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/SmoothFlow.lean) | `88700988e045ce0a35e44a7caaa923fff4f8b323` |
| `OAI/Geometry/PolarProducts/TensorCalculus.lean` | [`TensorCalculus.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/TensorCalculus.lean) | `4d4064314d3df02875a0f2e761fa35425a4897f3` |
| `OAI/Geometry/PolarProducts/MoserField.lean` | [`MoserField.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/MoserField.lean) | `01f2324cdce2fe6af91c90a82e306a91b02c65e0` |
| `OAI/Geometry/PolarProducts/MoserFlow.lean` | [`MoserFlow.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/MoserFlow.lean) | `fc7401628dc006d4f8ae8ae60d2b032461d71633` |
| `OAI/Geometry/PolarProducts/PotentialForms.lean` | [`PotentialForms.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/PotentialForms.lean) | `c3970ca558f2f42f9ed85443094af65946c7b484` |
| `OAI/Geometry/PolarProducts/PotentialDeformation.lean` | [`PotentialDeformation.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/PotentialDeformation.lean) | `a2599cf68b9ff948b4baa4c0053ae44aa20d0a2b` |
| `OAI/Geometry/PolarProducts/RegularizedMaximum.lean` | [`RegularizedMaximum.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/RegularizedMaximum.lean) | `5bd7d08731f28a967cf357bfe25d565ee7ac1978` |
| `OAI/Geometry/PolarProducts/RadialMap.lean` | [`RadialMap.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/RadialMap.lean) | `62d5264a24928f7c243d43bc59e5b79de056e683` |
| `OAI/Geometry/PolarProducts/HolomorphicBalls.lean` | [`HolomorphicBalls.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/HolomorphicBalls.lean) | `8c7c010369c39314a7dfe5faf594e848f3046c32` |
| `OAI/Geometry/PolarProducts/LogProfile.lean` | [`LogProfile.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/LogProfile.lean) | `e70eabbe8c8fe94c00a508b8828e79547555de22` |
| `OAI/Geometry/PolarProducts/LensMap.lean` | [`LensMap.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/LensMap.lean) | `66770dae6622d7ec08c082464cf49ca57443ff36` |
| `OAI/Geometry/PolarProducts/LensArea.lean` | [`LensArea.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/LensArea.lean) | `9fe41839868014881996e2447e8feb1027b509a9` |
| `OAI/Geometry/PolarProducts/LensEstimates.lean` | [`LensEstimates.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/LensEstimates.lean) | `49d26b3274a8f72c4ad8dfdc84ebdede02cf1cb7` |
| `OAI/Geometry/PolarProducts/HorizontalIntegrals.lean` | [`HorizontalIntegrals.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/HorizontalIntegrals.lean) | `79335d059df52078d67bf6b6ab5ff35d0063a5d8` |
| `OAI/Geometry/PolarProducts/TipEstimates.lean` | [`TipEstimates.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/TipEstimates.lean) | `acb5bb2ae47e546a0d36702361582b0800cbc813` |
| `OAI/Geometry/PolarProducts/LensBounds.lean` | [`LensBounds.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/LensBounds.lean) | `41dae90641f3946068a25be0378234b738113343` |
| `OAI/Geometry/PolarProducts/StripMaps.lean` | [`StripMaps.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/StripMaps.lean) | `38fed6a5084ef8b0272515b1d60a85a71fcdbfba` |
| `OAI/Geometry/PolarProducts/StripEmbedding.lean` | [`StripEmbedding.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/StripEmbedding.lean) | `2b059d70f5928eff182ec01d9bb2a10c35beca4a` |
| `OAI/Geometry/PolarProducts/MomentumBounds.lean` | [`MomentumBounds.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/MomentumBounds.lean) | `2646cee0ed84add3af7935c92e1ad62ddac9f6ea` |
| `OAI/Geometry/PolarProducts/PolarApproximation.lean` | [`PolarApproximation.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/PolarProducts/PolarApproximation.lean) | `3fa05f7cfd645265820ee3ee61c3032f887292ed` |
