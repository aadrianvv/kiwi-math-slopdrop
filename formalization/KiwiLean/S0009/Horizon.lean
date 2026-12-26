import KiwiLean.S0009.Moderate
import KiwiLean.S0009.Cylinder

/-! Comparison with killing at the diffusive scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Tilt

variable (V : Tilt)

def horizon (n : ℕ) := V.killed.law.restrict (duration n)

instance (n : ℕ) : IsFiniteMeasure (V.horizon n) := by unfold horizon; infer_instance

lemma paid_prefix {A : Set Word} (h : Stop A) (n : ℕ) :
    (V.horizon n).real (join A univ) ≤ V.killed.law.real A := by
  rw [horizon,measureReal_def,Measure.restrict_apply (word_meas _)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply V.killed.stop_prefix h ((duration_stop n).subset inter_subset_right)
  rintro _ ⟨⟨u,hu,v,_,rfl⟩,_⟩
  exact ⟨u,hu,v,rfl⟩

lemma reach_horizon (n : ℕ) : V.Reaches (V.horizon n) V.corr := by
  intro z A h E
  apply (V.paid_prefix ((tick_stop _ _).join h) n).trans
  simpa only [measureReal_def,V.before_kill ((tick_stop _ _).join h)]
    using V.reach_killed z A h E

lemma survival_lower {a : ℝ} {n : ℕ} (e : V.speed*√n = a) (s : V.speed ≤ 1/2) :
    1 ≤ exp (a^2)*V.survival^n := by
  have K : -(V.speed^2) ≤ log V.survival := by
    have := V.speed_pos
    linarith [(V.survival_log s).1,mul_le_mul_of_nonneg_right
      (show V.speed^2 ≤ 1/2 by nlinarith) (sq_nonneg V.speed)]
  rw [←e,mul_pow,sq_sqrt (by positivity),←exp_log (pow_pos V.survival_pos n),←exp_add,
    Real.log_pow,one_le_exp_iff]
  linarith [mul_le_mul_of_nonneg_right K (Nat.cast_nonneg (α := ℝ) n)]

theorem horizon_price {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    (m n : ℕ) {a : ℝ} (e : V.speed*√n = a) (s : V.speed ≤ 1/2)
    {A : Set Path} {W : Set Word}
    (h : ∀ p ∈ A, ∀ w ∈ duration n, Matches w (shift p m) → w ∈ W) :
    μ.real A ≤ exp (a^2) * (V.horizon n).real W := by
  have L : μ A ≤ μ (⋃ w : (W ∩ duration n : Set Word), cylinder m w) := by
    apply measure_mono_ae
    filter_upwards [S.has_word m n] with p hp
    intro g
    obtain ⟨w,hw,q⟩ := hp
    exact mem_iUnion.mpr ⟨⟨w,h p g w hw q,hw⟩,q⟩
  have H := (measure_ne_top μ (⋃ w : (W ∩ duration n : Set Word), cylinder m w))
  rw [S.cylinders_price m (n := n) inter_subset_right] at H L
  rw [horizon,measureReal_def,measureReal_def,Measure.restrict_apply (word_meas _),
    V.killed_length (n := n) inter_subset_right,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (pow_pos V.survival_pos n).le,←mul_assoc]
  exact (ENNReal.toReal_mono H L).trans (le_mul_of_one_le_left ENNReal.toReal_nonneg
    (V.survival_lower e s))

lemma at_scale {a : ℝ} (ap : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∃ V : Tilt, V.speed*√n = a ∧ V.speed ≤ 1/2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((2*a)^2))]
    with n hn
  have q : 2*a < √n := Real.lt_sqrt_of_sq_lt hn
  have p : 0 < √n := by linarith
  have D : a/√n ≤ 1/2 := (div_le_iff₀ p).mpr (by linarith)
  obtain ⟨V,e⟩ := realize_speed (div_pos ap p) (by linarith : a/√n < 1)
  exact ⟨V,by rw [e,div_mul_cancel₀ _ p.ne'],by rwa [e]⟩

end Tilt
end KiwiLean.S0009
