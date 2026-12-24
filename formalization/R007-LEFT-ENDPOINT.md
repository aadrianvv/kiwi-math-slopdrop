# R007: true Boltzmann wings and the left endpoint (partial)

For a fixed Durfee side, choose independently two infinite sequences of unit exponential variables. On physical scale (M>0), the coordinate of rank (i) is the floor of (M E_i/i). Its pushforward is exactly the corresponding geometric measure. Both wings, all cutoffs, and all sample sizes use the same coordinates.

* `ActualCutCoupling.true_two_wing_law` and `ActualLeftEndpoint.readWings_rounded` (namespace `KiwiLean.R007.BlockFourier`): the pair of finite rounded rows has the repository's original `R007.pairLaw`.
* `actualEnd_error`: for the uncentered difference of true capped graphical sums, divided by (M), the mean-square rounding cost is at most (d k^2/(2M^2)), not a sum of worst-case biases. `signed_row_two_sided` gives an exponential tail for paired coordinate rounding with any finite nonnegative weights.
* `expBasketEnergy` and `ref_series_converges`: the series with coefficients `min(1,k/i)` and iid paired exponential differences converges in L²; the squared tail after (n) is at most (2k^2/n).
* `exact_left_endpoint_converges`: on that common space, for every fixed (k), the original capped differences and the exponential truncations converge in L² to the **same** limit whenever (d\to\infty) and (d/M^2\to0). Here `actualEndPoint` indexes (d=n+1).

The terminal local CLT is recorded in [the separate terminal scope note](R007-TERMINAL-LOCAL-LIMIT.md); `CompactLocalLimit` now establishes uniformity over every compact standardized-target window. These are unconditioned fixed-cut statements plus terminal lattice conditioning. They do **not** condition the full left process on Gaussian persistence and do not close either of the rank's two sharp equivalents.
