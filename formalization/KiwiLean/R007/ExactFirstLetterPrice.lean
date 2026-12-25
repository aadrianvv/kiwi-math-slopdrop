import KiwiLean.R007.PrefixTransfer
import KiwiLean.R007.HistogramLaws

/-! Uniform small-inventory bound at *exact* total size. The observed
quantity is the actual first unfavorable column count, not the
unconditioned Boltzmann count nor a typically-conditioned surrogate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Sharp
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset Set
open scoped ENNReal Classical Topology

theorem first_letter_price {M : ℝ} (p : 0 < M) (t : ℕ) :
    (pairLaw (boltzTilt M p) 1).real {v | v.1 0 < t} ≤ (t:ℝ)/M := by
  let q := boltzTilt M p
  let f := fun v : ArrayPair 1 => v.1 0
  let μ := pairLaw q 1
  let ν := geometricMeasure (geomSuccess q 0)
  have wp : MeasurePreserving (fun v : Fin 1 → ℕ => v 0) (wingLaw q 1) ν :=
    ⟨measurable_pi_apply _,wing_marginal q 0⟩
  have mp : MeasurePreserving f μ ν := wp.comp measurePreserving_fst
  have ce : {v : ArrayPair 1 | v.1 0 < t} = (f ⁻¹' Ici t)ᶜ := by
    ext v
    change v.1 0 < t ↔ ¬t ≤ v.1 0
    omega
  change μ.real _ ≤ _
  rw [ce,measureReal_compl (mp.measurable measurableSet_Ici),probReal_univ,
    measureReal_def,mp.measure_preimage measurableSet_Ici.nullMeasurableSet]
  have H := geometric_exp_tail M p 0 t
  change (geometricMeasure (geomSuccess q 0)).real (Ici t)=_ at H
  change 1-ν.real (Ici t) ≤ _
  simp only [Nat.cast_zero,zero_add,neg_one_mul] at H
  rw [show ν.real (Ici t)=_ from H]
  rw [neg_div]
  linarith only [Real.add_one_le_exp (-((t:ℝ)/M))]

theorem scarcity_price : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
    fraction n (fun u => countX 0 u < t) ≤ B*((t:ℝ)/temperature n+shortCost n) := by
  obtain ⟨B,hB,H⟩ := low_array_transfer
  refine ⟨B,hB,?_⟩
  filter_upwards [H,temperature_large.eventually_ge_atTop (2/sideCut)] with n hn hM
  intro t
  have C : ((1:ℕ):ℝ) ≤ sideCut * temperature n/2 := by
    have hh := (div_le_iff₀ cut_pos).mp hM
    rw [mul_comm] at hh
    norm_num
    linarith only [hh]
  let E : Set (ArrayPair 1) := {v | v.1 0<t}
  exact (hn 1 C E).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (first_letter_price (temperature_pos n) t) _) hB.le)

#print axioms first_letter_price
#print axioms scarcity_price
end KiwiLean.R007.Switch.Low.Sharp

