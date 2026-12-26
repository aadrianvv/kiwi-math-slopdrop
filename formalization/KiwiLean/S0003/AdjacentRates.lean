import KiwiLean.S0003.ExtraSite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial growth in the outer neighborhood size is harmless
against a fixed exponential gain for one additional vacancy. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]
  {E : ι → Experiment α Ω} {l : Filter ι} {u : ι → ℝ}
  {G : ι → Mesh α} {A : ι → α → Set Ω}

lemma degree_decay (large : Tendsto u l atTop) {D p : ℝ}
    (size : ∀ᶠ i in l, (E i).degree ≤ D * u i ^ p)
    {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    Tendsto (fun i => (E i).degree * (C * exp (-c * u i))) l (𝓝 0) := by
  have B := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp large).const_mul (D*C)
  rw [mul_zero] at B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B ?_ ?_
  · exact Eventually.of_forall fun i => mul_nonneg (E i).deg_nn (by positivity)
  filter_upwards [size] with i hi
  refine (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ C * exp (-c * u i))).trans ?_
  simp only [Function.comp_apply]
  exact le_of_eq (by ring)

theorem adjacent_rates (large : Tendsto u l atTop) {D p : ℝ}
    (size : ∀ᶠ i in l, (E i).degree ≤ D * u i ^ p)
    (survey : ∀ᶠ i in l, (E i).Survey (G i) (A i))
    {k : ℕ} {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (cost : ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ j ∈ (E i).grid.fringe s,
      (G i).Apart (insert j s) →
      (E i).law.real (joint (A i) (insert j s)) ≤ (E i).cap^k * (C * exp (-c * u i))) :
    ∃ r : ι → ℝ, Tendsto (fun i => (E i).degree*r i) l (𝓝 0) ∧
      ∀ᶠ i in l, 0 ≤ r i ∧ ∀ s ∈ (E i).grid.layer k, ∀ j ∈ (E i).grid.fringe s,
        (E i).law.real (joint (E i).event (insert j s)) ≤ (E i).cap^k*r i := by
  refine ⟨_,degree_decay large size hc hC,?_⟩
  filter_upwards [survey,cost] with i hi h
  refine ⟨by positivity,?_⟩
  intro s hs j hj
  exact (E i).extra_site hi hs hj (mul_nonneg (pow_nonneg (E i).cap_nn _) (by positivity))
    (h s hs j hj)

end KiwiLean.S0003
