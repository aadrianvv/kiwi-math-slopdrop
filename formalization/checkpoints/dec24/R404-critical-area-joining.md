# R404 · two critical-area measurement bridges

These auxiliary theorems do not give a new green badge or assume an independent continuum area field.

- `KiwiLean.R404.GPSUnmarked.finite_measurable_graph_join`: if a state converges in law and each separately marked state converges to the graph of its measurable observation of that same limiting state, the state and the entire finite vector converge jointly. This holds for arbitrary dependence of the original observations, indexed by a finite set and taking values in a complete separable metric space.
- `KiwiLean.R404.UnmarkedArea.critical_state_and_fixed_cell`: given one joint weak GPS state–area law in a metric realization, continuous state and weak finite-measure projections, and a fixed Borel cell whose frontier has zero limiting area almost surely, the state and the cell's actual mass converge jointly. Vanishing total mass is included. This reduces the single-cell step to ordinary probability Portmanteau; there is no assumption of absolute continuity of a random area measure.

[Garban–Pete–Schramm, Theorem 5.1](https://arxiv.org/pdf/1008.1378#page=68) is formulated for one fixed proper annulus. It does not by itself assert simultaneous convergence for independently specified annuli, nor joint signed percolation/occupation convergence. The lemmas above explain why a new simultaneous-annuli convergence prior is unnecessary once the individual sources are accurately identified.

Strict Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; `-j1 -DwarningAsError=true --error=hasSorry`; each displayed theorem reports exactly `[propext, Classical.choice, Quot.sound]`.

| Module | SHA-256 source | SHA-256 native object | Terminal replay |
| --- | --- | --- | ---: |
| `Dec24FiniteMeasuredGraphs` | `9ba5f329cd95e936bf0c286a6b30f46162b50d53e0e1223f8900a467c9d38482` | `19e4074f3e80c03dbe2bde3422f0d9e97b1ef56af549f3efa1225ec77c5933c3` | 2.446s |
| `Dec24GPSCellMapping` | `835159b81fe4ba849b5ad974ca4127011ef9b78aa98653770be7cd32310200e0` | `1dd110371607cf558ed4f02d2222150fd64123000df4846a80790e96c4451d05` | 2.016s |

Remaining work includes the actual external GPS area-prior realization, physical fixed-cell null boundaries and normalization, a common-parameter physical stencil, continuum occupation/mesh assembly, and the remaining percolation inputs. The two theorems are reusable steps, not independent R404 results.
