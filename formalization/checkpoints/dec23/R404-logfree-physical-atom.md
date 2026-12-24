# R404 real critical-atom matching in the log-free moving window

From only the positive Euclidean disk one-arm amplitude at criticality, for the actual triangular Bernoulli laws and any biases with |2p_n−1|√n→0, we prove

n^(96/91) [P_{p_n}(|C(0)|=n) − P_{1/2}(|C(0)|=n)] → 0.

Under an additional actual critical atom amplitude κ, the tilted normalized atoms converge to exactly that κ. This second statement does not assert an amplitude from mere two-sided critical order. Neither theorem is a fixed-nonzero-λ result; the complete ranked leading profile remains open in Lean.

The source is `formalization/KiwiLean/R404/Dec23LogFreeCardinality.lean`. Strict native check of the original file against the shared canonical direct objects (Lean 4.35.0, single worker, all warnings/sorry rejected, exit 0); all three public endpoints depend only on `propext, Classical.choice, Quot.sound`. `R404-logfree-full-Fisher.log` is the actual direct numerical predecessor. Its source split in 335c623f avoids loading eight irrelevant central-window predecessors, with exactly the same physical Fisher premise supplied by the already strict `Dec23LogFreeFisherSites`.

Proof chain: finite stopped-record Hellinger from critical explored volume; true multiseed 803:1 susceptibility gives two-colour strip control, plus moving translated one-arm bounds; these supply every ordinary Fisher shell in |δ|R^(91/96)→0. The complete finite plus last-shell Fourier argument yields a uniform first difference bound past n for the same, frozen p_n. Meanwhile true event total variation gives n^(5/91) times the signed size-tail ℓ¹ distance tending to zero. Telescoping the squares upgrades this ℓ¹ control to the actual atom itself, without a logarithm. No off-critical P4/P6, GPS process, exact finite-size scaling length or area convergence input.
