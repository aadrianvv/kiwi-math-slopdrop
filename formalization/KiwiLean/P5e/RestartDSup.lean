import KiwiLean.P5e.RestartDStop
import KiwiLean.P5d.GaussianExcursion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}

open Real

/-- At the single-cell mesh, P5d's maximal inequality and Gaussian
endpoint tail control the entire unit trajectory. -/
theorem norm_tail (hX : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    {r : ℝ} (hr : 0 < r) (hc : 2 * traceVariance X (P : Measure Ω) ≤ (r/12)^2) :
    (B : Measure (Piece d)).real {w | r ≤ ‖w‖} ≤
      4*(d:ℝ)*exp (traceVariance X (P : Measure Ω)/2)*exp (-(1/24)*r) := by
  let a := r/12
  have ha : 0 < a := by unfold a; positivity
  have hs : {w : Piece d | r ≤ ‖w‖} ≤ᵐ[(B : Measure (Piece d))] badMesh 0 (6*a) := by
    filter_upwards [hB.start] with w hw
    intro hn
    have hex : ∃ t : ↥unitInterval, 6*a < ‖w t‖ := by
      by_contra! h
      have hh := (w.norm_le (show 0 ≤ 6*a by positivity)).mpr h
      exact (show 6*a < r by unfold a; linarith).not_ge ((show r ≤ ‖w‖ from hn).trans hh)
    obtain ⟨t,ht⟩ := hex
    refine ⟨t,0,?_,?_⟩
    · change dist (t:ℝ) (0:ℝ) ≤ 1 / ((0:ℕ) + (1:ℝ))
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1,Nat.cast_zero,zero_add,
        div_one] using t.property.2
    · rwa [hw,dist_zero_right]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans ?_
  have h₁ := hX.brownian_oscillation hB (m := 0) (k := 0) rfl ha (by simpa [a] using hc)
  have h₂ := hB.endpoint_tail 0 ha
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  simp only [Nat.cast_zero,zero_add,Nat.cast_one,Real.sqrt_one,one_mul]
  rw [show traceVariance X (P : Measure Ω) / 2 - a/2 =
      traceVariance X (P : Measure Ω) / 2 + -(1/24)*r by unfold a; ring,Real.exp_add]
  ring

theorem unit_integrable (hX : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B) :
    Integrable (fun w : Piece d => ‖w‖) (B : Measure (Piece d)) := by
  let μ := (B : Measure (Piece d))
  let s (n : ℕ) := {w : Piece d | (n:ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (n:ℝ)+1}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hu : ⋃ n, s n = univ := by
    apply eq_univ_iff_forall.mpr
    intro w
    exact mem_iUnion.mpr ⟨⌊‖w‖⌋₊,Nat.floor_le (norm_nonneg _),(Nat.lt_floor_add_one _).le⟩
  have hi (n : ℕ) : IntegrableOn (fun w : Piece d => ‖w‖) (s n) μ := by
    refine IntegrableOn.of_bound (f := fun w : Piece d => ‖w‖) (measure_lt_top μ (s n)) measurable_norm.aestronglyMeasurable
      ((n:ℝ)+1) ((ae_restrict_iff' (hs n)).mpr (ae_of_all _ fun w hw => ?_))
    rw [norm_norm]
    exact hw.2
  let C := 4*(d:ℝ)*exp (traceVariance X (P : Measure Ω)/2)
  have hg : Summable (fun n : ℕ => C * (((n:ℝ)+1) * exp (-(1/24)*(n:ℝ)))) := by
    apply Summable.mul_left
    have h₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 (by norm_num : 0 < (1:ℝ)/24)
    have h₀ := Real.summable_pow_mul_exp_neg_nat_mul 0 (by norm_num : 0 < (1:ℝ)/24)
    simpa only [pow_one,pow_zero,add_mul,one_mul] using h₁.add h₀
  have hsum : Summable (fun n : ℕ => ∫ w in s n, ‖‖w‖‖ ∂μ) := by
    apply hg.of_norm_bounded_eventually_nat
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (12 * (1 + √(2 * traceVariance X (P : Measure Ω)))))] with n hn
    have hn' : 0 < (n:ℝ) := lt_trans (show 0 < 12 * (1 + √(2 * traceVariance X (P : Measure Ω))) by positivity) hn
    have hc : 2 * traceVariance X (P : Measure Ω) ≤ ((n:ℝ)/12)^2 :=
      (Real.sqrt_le_iff.mp (show √(2 * traceVariance X (P : Measure Ω)) ≤ (n:ℝ)/12 by
        linarith)).2
    have hb := (measureReal_mono (show s n ⊆ {w | (n:ℝ) ≤ ‖w‖} from fun _ hw => hw.1)
      (measure_ne_top μ _)).trans (norm_tail hX hB hn' hc)
    refine (norm_setIntegral_le_of_norm_le_const (f := fun w : Piece d => ‖‖w‖‖) (measure_lt_top μ (s n))
      (C := (n:ℝ)+1) (fun w hw => ?_)).trans ?_
    · rw [norm_norm,norm_norm]
      exact hw.2
    · refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      unfold C
      ring
  simpa only [hu,integrableOn_univ] using integrableOn_iUnion_of_summable_integral_norm hi hsum

theorem window_integrable (hX : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B) :
    Integrable (fun x => ‖normWindow 1 x‖) (Law B) := by
  have h : Integrable (fun w : Piece d => ‖w‖) ((Law B).map (normWindow 1)) := by
    rw [unit_map hB]
    exact unit_integrable hX hB
  exact h.comp_measurable (normWindow_meas _)

#print axioms window_integrable

end
end KiwiLean.P5e.RestartD
