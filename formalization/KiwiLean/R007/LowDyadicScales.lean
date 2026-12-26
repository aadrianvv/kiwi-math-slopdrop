import KiwiLean.R007.LowSurvivalTransfer

/-! # Concatenating physical Gaussian windows for the low-array comparison -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier
open scoped ENNReal Classical Topology

theorem append_product {E : Type*} [MeasurableSpace E] (r d : ℕ)
    (ν : Fin (r+d) → Measure E) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun z : (Fin r → E) × (Fin d → E) => Fin.append z.1 z.2)
      ((Measure.pi (fun i => ν (Fin.castAdd d i))).prod
        (Measure.pi (fun i => ν (Fin.natAdd r i)))) (Measure.pi ν) := by
  let f (z : (Fin r → E) × (Fin d → E)) := Fin.append z.1 z.2
  have mf : Measurable f := by
    apply Measurable.of_eval
    intro i
    obtain ⟨i,rfl⟩ := (@finSumFinEquiv r d).surjective i
    cases i with
    | inl i =>
      change Measurable (fun z : (Fin r → E) × (Fin d → E) => Fin.append z.1 z.2 (Fin.castAdd d i))
      simp only [Fin.append_left]
      exact (measurable_pi_apply i).comp measurable_fst
    | inr i =>
      change Measurable (fun z : (Fin r → E) × (Fin d → E) => Fin.append z.1 z.2 (Fin.natAdd r i))
      simp only [Fin.append_right]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨mf,(Measure.pi_eq (fun s ms => ?_)).symm⟩
  rw [Measure.map_apply mf (MeasurableSet.univ_pi ms)]
  have he : f ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => s (Fin.castAdd d i)) ×ˢ (Set.univ.pi fun i => s (Fin.natAdd r i)) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa only [f,Fin.append_left] using h (Fin.castAdd d i),
        fun i => by simpa only [f,Fin.append_right] using h (Fin.natAdd r i)⟩
    rintro ⟨ha,hb⟩ i
    obtain ⟨i,rfl⟩ := (@finSumFinEquiv r d).surjective i
    cases i with
    | inl i =>
      change f z (Fin.castAdd d i) ∈ s (Fin.castAdd d i)
      simpa only [f,Fin.append_left] using ha i
    | inr i =>
      change f z (Fin.natAdd r i) ∈ s (Fin.natAdd r i)
      simpa only [f,Fin.append_right] using hb i
  rw [he,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,Fin.prod_univ_add]

def α : ℝ := 1/2 - 1/192
theorem alpha_pos : 0 < α := by unfold α; norm_num
theorem alpha_le_one : α ≤ 1 := by unfold α; norm_num

theorem cut_scale {d L k : ℕ} (hd : 0 < d) (hL : d ≤ L) (hk : 0 < k) :
    min 1 ((k:ℝ)/L) * (2*(d:ℝ))^α ≤ 2*(k:ℝ)^α := by
  have hp : (0:ℝ) < d := by positivity
  have hq : (d:ℝ) ≤ L := by exact_mod_cast hL
  have hr : (0:ℝ) < k := by positivity
  have hb : (2:ℝ)^α ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    alpha_le_one).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,mul_left_comm]
  apply mul_le_mul hb _ (by positivity) (by positivity)
  rcases le_total (d:ℝ) k with h|h
  · exact (mul_le_of_le_one_left (by positivity) (min_le_left ..)).trans
      (Real.rpow_le_rpow hp.le h alpha_pos.le)
  apply (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
    (div_le_div_of_nonneg_left hr.le hp hq)) (by positivity : 0 ≤ (d:ℝ)^α)).trans
  have hs := Real.rpow_le_rpow_of_nonpos hr h (sub_nonpos.mpr alpha_le_one)
  rw [Real.rpow_sub hp,Real.rpow_sub hr,Real.rpow_one,Real.rpow_one] at hs
  rw [div_mul_eq_mul_div,mul_comm (k:ℝ),← div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_right hs hr.le).trans_eq (div_mul_cancel₀ _ hr.ne')

#print axioms append_product
#print axioms cut_scale
end KiwiLean.R007.Switch.Low
