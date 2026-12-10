import KiwiLean.Wave5_6PoleSupport.ClusterTrace

open scoped ENNReal NNReal Topology
open FormalMultilinearSeries
open KiwiLean.Wave5_6.General KiwiLean.Wave5_6.Criterion
namespace KiwiLean.Wave5_6

/-- The actual reciprocal's continued meromorphic germ has a pole on
the root-of-minus-one ray. What remains external is the existence of
meromorphic continuation agreeing with the Taylor series on its disc. -/
theorem actual_cluster_pole_of_meromorphic_extension {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1)))
    (ζ : ℂ) (hζ : ζ^d = -1) (F : ℂ → ℂ) (hM : ∀ z, MeromorphicAt F z)
    (hAgree : ∀ z, ‖z‖ₑ < (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius →
      F z = (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).sum z) :
    ∃ R : ℝ≥0, 0 < R ∧ R ≤ period ∧
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius = R ∧
      meromorphicOrderAt F (ζ*((R:ℝ):ℂ)) < 0 := by
  obtain ⟨R,hR0,hR⟩ := realCluster_exists_finite_radius σ d hd rule period hper growth
  have Hq := (realClusterRadius_eq_reciprocal σ d hd rule).symm.trans hR
  have HRb : R ≤ period := by
    have H := reciprocal_radius_le_period σ d hd rule period hper growth
    rw [Hq] at H
    exact_mod_cast H
  have hζ0 : ζ≠0 := by
    intro hz
    simp [hz,hd.ne'] at hζ
  have hS : ζ^m ≠ 0 := pow_ne_zero m hζ0
  let A := (avoidanceEGF (σ:=σ))⁻¹
  let lin : ℂ := -(ζ*(PowerSeries.coeff 1 A:ℝ))
  let off : ℂ := -(PowerSeries.coeff 0 A:ℝ)
  refine ⟨R,hR0,HRb,Hq,meromorphic_pole_on_ray _ R hR hR0 F ζ (ζ^m) lin off
    hζ0 hS (hM _) ?_⟩
  intro t ht0 ht
  have hN : ‖ζ*(t:ℂ)‖=t := by
    rw [norm_mul,norm_of_root_neg_one hd hζ,one_mul,Complex.norm_real,Real.norm_of_nonneg ht0.le]
  have hD : ‖ζ*(t:ℂ)‖ₑ < (complexSeries A).radius := by
    rw [Hq,enorm_eq_nnnorm]
    exact_mod_cast (show ‖ζ*(t:ℂ)‖ < (R:ℝ) by rwa [hN])
  rw [hAgree _ hD,rotated_actual_reciprocal_trace σ d hd rule ζ hζ R hR t ht0 ht]
  rw [← mul_assoc,inv_mul_cancel₀ hS,one_mul,Complex.ofReal_re]

#print axioms actual_cluster_pole_of_meromorphic_extension
end KiwiLean.Wave5_6
