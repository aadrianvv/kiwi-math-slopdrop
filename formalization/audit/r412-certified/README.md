# R412: the fixed-host metric approximation

[Lean endpoint](../../KiwiLean/R412/SearchTapeFixedHostEndpoint.lean) · [Graph-machine specification](../../KiwiLean/R412/SearchTapeGraphClaim.lean) · [Ranked proof](../../../results/graphs-and-algorithms/r412-fixed-host-metric-embedding/PROOF.md)

Fix an enumeration of a finite connected host topology $H$ with an edge. On every connected, unweighted graph on $n\ge2$ vertices, the program takes the graph order $n$ and its ordinary $n^2$-bit row-major adjacency table, constructs its candidate deck, and uses independent flat Boolean packets. Its probability of still waiting tends to zero. The initial work plus the mean bit work at first exit is at most $(n+2)^{K_H}$. This is an existence bound for the fixed host, not a practical exponent or a native-hardware benchmark.

Every returned binary archive represents a valid, noncontracting subdivision embedding. Its rational score lies between the positive-real-length infimum `H.optimum G` and `2 * Spread.price (hostCatalogueSize H) * H.optimum G * Real.log (2*n)^31`. Neither an optimal embedding, a successful candidate, an LP solution nor a favourable coin outcome is a program input.

### Verified declarations

The three closing declarations, in `KiwiLean.R412.Routing.Diagram.Search.StaticMeter`, are:

- `fixed_host_bit_time_approximation`: a single exponent for the full program.
- `arbitrary_encoded_input`: every valid adjacency tape representing an arbitrary connected input graph.
- `every_connected_graph`: existence of an explicit tape for each graph on `Fin n` together with the same guarantees.

The [kernel audit](endpoint.log) for all three reports only `propext`, `Classical.choice`, and `Quot.sound`.

### Reproducing the check

This packet covers **1,664 local Lean modules** and **3,446 direct local import edges**. [The compressed manifest](closure.json.gz) links each exact source and its Git blob to the kernel-checked object and every local import-object digest; [source.sha256](source.sha256) lists the source checksums. The native object digests document the actual checked build. A fresh installation need not reproduce identical machine-dependent artifacts.

Use the repository's `lean-toolchain` (Lean 4.35.0), locked dependencies, and compiled mathlib at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, run:

```sh
python3 formalization/audit/r412-certified/verify.py
```

The check verifies the entire local source/import graph and recompiles it in a fresh output directory with `-j1 -DwarningAsError=true --error=hasSorry`. It then checks the closing declarations' axiom lists.
 
For a quick integrity check without invoking Lean, pass `--sources-only` to the same script. This checks source and archived dependency fingerprints; it does not replace the strict native replay.
