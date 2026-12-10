import KiwiLean.Wave5_6PoleSupport.ClusterPhase
import KiwiLean.Wave5_6PoleSupport.RealRadiusTranslation
import KiwiLean.Wave5_6Criterion

open scoped ENNReal NNReal Topology
open FormalMultilinearSeries
open KiwiLean.Wave5_6.General KiwiLean.Wave5_6.Criterion
namespace KiwiLean.Wave5_6

theorem radius_eq_of_nnnorm_tail (p : FormalMultilinearSeries ℝ ℝ ℝ)
    (q : FormalMultilinearSeries ℂ ℂ ℂ) (K : ℕ)
    (h : ∀ n ≥ K, ‖p n‖₊ = ‖q n‖₊) : p.radius = q.radius := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply q.le_radius_of_summable_nnnorm
    apply (NNReal.summable_nat_add_iff K).mp
    have H := (NNReal.summable_nat_add_iff K).mpr (p.summable_nnnorm_mul_pow hr)
    exact H.congr (fun i => by rw [h (i+K) (by omega)])
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply p.le_radius_of_summable_nnnorm
    apply (NNReal.summable_nat_add_iff K).mp
    have H := (NNReal.summable_nat_add_iff K).mpr (q.summable_nnnorm_mul_pow hr)
    exact H.congr (fun i => by rw [← h (i+K) (by omega)])

theorem realClusterRadius_eq_reciprocal {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1) :
    (ofScalars ℝ (fun n => (positiveClusterCoeff σ n:ℝ))).radius =
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius := by
  apply radius_eq_of_nnnorm_tail _ _ 2
  intro n hn
  apply NNReal.eq
  rw [scalar_nnnorm_nonnegative,coe_nnnorm,complexSeries,ofScalars_norm,
    Complex.norm_real,Real.norm_eq_abs,absolute_reciprocal_coeff d hd rule (by omega)]
  simp [positiveClusterCoeff,show 1<n by omega]

/-- The nonnegative cluster series has the actual reciprocal's finite
positive radius, rather than a radius chosen as an external input. -/
theorem realCluster_exists_finite_radius {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1))) :
    ∃ R : ℝ≥0, 0 < R ∧
      (ofScalars ℝ (fun n => (positiveClusterCoeff σ n:ℝ))).radius = R := by
  let p := ofScalars ℝ (fun n => (positiveClusterCoeff σ n:ℝ))
  have HU : p.radius ≤ (period:ℝ≥0∞) := by
    change (ofScalars ℝ (fun n => (positiveClusterCoeff σ n:ℝ))).radius ≤ _
    rw [realClusterRadius_eq_reciprocal σ d hd rule]
    exact reciprocal_radius_le_period σ d hd rule period hper growth
  have H0 : 0 < p.radius := by
    change 0 < (ofScalars ℝ (fun n => (positiveClusterCoeff σ n:ℝ))).radius
    rw [realClusterRadius_eq_reciprocal σ d hd rule]
    exact (by norm_num : (0:ℝ≥0∞)<((1/2:ℝ≥0):ℝ≥0∞)).trans_le
      (radius_half_of_coeff_bound _ (reciprocal_coeff_abs_upper (σ:=σ)))
  have hFin : p.radius ≠ ∞ := ((lt_of_le_of_lt HU (ENNReal.natCast_lt_top period))).ne
  refine ⟨p.radius.toNNReal,?_ ,(ENNReal.coe_toNNReal hFin).symm⟩
  exact_mod_cast (show (0:ℝ≥0∞)<(p.radius.toNNReal:ℝ≥0∞) by rwa [ENNReal.coe_toNNReal hFin])

#print axioms realCluster_exists_finite_radius
end KiwiLean.Wave5_6
