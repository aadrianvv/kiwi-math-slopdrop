# Scoped additional review for R325

This does not change the review status of the original ranked claim.

## December 15 companion review

[Companion manuscript](../../results/analysis-probability-and-optimization/r325-online-mst/FINITE-N-RATE.md). Adds a uniform $O(n^{-1/9})$ error to the limiting unrestricted optimum evaluated at the empirical starting-forest profile, for uniform single-offer, exponential single-offer and Poisson offers.

The proof has an independent mathematical read covering the Bellman consistency estimate, the shrinking completion reserve and the joint choice of cutoffs.

R325 and its PROFILES companion cover qualitative convergence for uniform single-offer and Poisson with initial forests. Li proves unrestricted singleton-start convergence in all three models and has an infinite-population truncation estimate; Irlbeck supplies the uniform single-offer convergence. The new bound controls finite population size.

The exponent is not claimed optimal. The earlier qualitative initial-profile convergence is not a new result here. This does not compare the performance of one online policy across models.
