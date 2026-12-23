# R412: scope of the exact fixed-host approximation formalization

**Lean verified.** On 23 December 2026 the full ranked endpoint and its exact 1,664-module local dependency closure passed strict native kernel checks. No `sorry` or additional axioms are used.

## Ranked theorem

[The ranked manuscript](../results/graphs-and-algorithms/r412-fixed-host-metric-embedding/PROOF.md) concerns fixed finite connected graph topology with at least one edge, an arbitrary connected unweighted source graph with n≥2 vertices, and the infimum of multiplicative distortion over subdivisions whose edges have unrestricted positive real lengths. The output is a finite noncontracting subdivision embedding. Expected runtime is polynomial in n, with constants dependent on the fixed host. There is no host-parameter FPT claim and no weighted-source claim.

## Endpoint and scope map

The checked exact endpoint is `KiwiLean.R412.Routing.Diagram.Search.StaticMeter.every_connected_graph`, in `KiwiLean/R412/SearchTapeFixedHostEndpoint.lean`, together with `arbitrary_encoded_input` and `fixed_host_bit_time_approximation`. It quantifies over each finite fixed `Diagram V E` with a connectedness witness `H.Whole` and nonempty edge type. For every graph on `Fin n` (arbitrary labels can be relabelled), the actual n² adjacency-bit input is constructed, and no true LP, optimizer, lucky row, random event or optimal embedding is supplied. `H.optimum` is the infimum of `H.Admits`, quantifying over strictly positive real edge lengths, an injective placement, and positive scaling. The returned finite positive-integer subdivision and exact rational score are checked against the actual source and host, not only a guessed approximation.

- Actual initial encoder and graph page enumeration, including all absent/rejected candidates.
- Real signed normalized LP gate, paid exact optimization and Frank–Wolfe/clock transitions. Arbitrary retained and discarded rows are accounted for.
- Terminal verification charges every original field read, geometry and setup, report, paint, slot, grid and output operation; each possible released rational offer has a polynomial width bound.
- The first-exit formula is on the stored executable machine with fixed original pages and a sequence of independent flat Boolean packets: its waiting probability tends to zero; its finite expected total includes one startup plus expected per-step work on running trajectories. No expected cost is charged to an unexecuted mathematical oracle.
- Each actual successful output has score between the optimum and `2 * price (hostCatalogueSize H) * H.optimum G * log(2n)^31`, with the host factor fixed. Actual validity and a finite embedding witness accompany the score.

The formalization does not assert extracted binary performance on a specific machine, a host-independent time exponent, arbitrary weighted graphs, an optimum attained among positive real lengths, nor a sharp approximation constant.

## Reproducibility

Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned. The exact local closure contains 1,664 strict source/object receipts with the direct dependency hashes reconciled; all three ranked declarations report precisely `propext`, `Classical.choice`, and `Quot.sound`. The [native endpoint log](audit/r412-certified/endpoint.log), [source hashes](audit/r412-certified/source.sha256), and [portable independent checker](audit/r412-certified/README.md) document the verification. To replay the complete closure in a fresh temporary object directory, run `bash formalization/replays/check-r412.sh` from the repository root. The optional `--sources-only` flag checks the source manifest, not native elaboration. The native receipts come from strict incremental replay under matching dependency hashes, not from a claimed second full cold replay on this release checkout.
