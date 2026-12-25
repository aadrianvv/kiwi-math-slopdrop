# R007 genuine ordinary positive persistence floor

The terminal actual_gibbs_retained_continuous_floor specializes the native exact Gibbs sampler and genuine physical all-integer coupling to the continuous hard Gaussian event, without a new probability hypothesis. actual_gibbs_normalized_lower_floor consequently proves a strictly positive uniform lower bound for the actual unconditioned ordinary sign probabilities, normalized by exp(theta log(m+1)), for every sufficiently large m <= M. Theta comes from the actual finite continuous Gaussian survival prefactor. This is a lower bound, not an ordinary or fixed-size leading equivalent.

Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Exact native 619-source closure, terminal compiler exited 0 in 5.86 seconds with warnings as errors and --error=hasSorry. Both endpoints print only propext, Classical.choice, Quot.sound. 
1ef97b15edf87930de5e0409121eb00b605affe61eb72d262508f0007e476337  formalization/KiwiLean/R007/OrdinaryActualPositiveFloor.lean
752cbc459d0769ec45ce5c6808f64ad16ce3b961641828468a8b38f8d51e10d1  formalization/.lake/build/lib/lean/KiwiLean/R007/OrdinaryActualPositiveFloor.olean
'KiwiLean.R007.Gaussian.actual_gibbs_normalized_lower_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R007.Gaussian.actual_gibbs_retained_continuous_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
