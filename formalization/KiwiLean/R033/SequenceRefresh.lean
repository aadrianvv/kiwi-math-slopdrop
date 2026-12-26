import KiwiLean.R033.HalflineUnique
import KiwiLean.R033.PrefixResampling

/-! Transporting each permitted prefix resampling to a common sequence space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def sequenceRefresh (e : Z ≃ᵐ X × Y) (γ : Measure X) (A : Set (X × Y)) : Kernel Z Z :=
  ((prefixUpdateKernel γ A).map e.symm) ∘ₖ Kernel.deterministic e e.measurable

theorem sequenceRefresh_markov (e : Z ≃ᵐ X × Y) (γ : Measure X) [IsProbabilityMeasure γ]
    {A : Set (X × Y)} (ma : MeasurableSet A) : IsMarkovKernel (sequenceRefresh e γ A) := by
  let _ : IsMarkovKernel (prefixUpdateKernel γ A) :=
    Kernel.IsMarkovKernel.map _ (prefixUpdate_meas ma)
  let _ : IsMarkovKernel ((prefixUpdateKernel γ A).map e.symm) :=
    Kernel.IsMarkovKernel.map _ e.symm.measurable
  unfold sequenceRefresh
  infer_instance

theorem sequenceRefresh_invariant (e : Z ≃ᵐ X × Y) (γ : Measure X)
    (A : Set (X × Y)) (P : Measure Z) :
    sequenceRefresh e γ A ∘ₘ P = P ↔ prefixUpdateKernel γ A ∘ₘ P.map e = P.map e := by
  unfold sequenceRefresh
  rw [← Measure.comp_assoc, Measure.deterministic_comp_eq_map, ← Measure.map_comp _ _ e.symm.measurable]
  constructor
  · intro h
    simpa only [e.map_map_symm] using congrArg (fun Q : Measure Z => Q.map e) h
  · intro h
    rw [h,e.map_symm_map]

#print axioms sequenceRefresh_invariant
#print axioms sequenceRefresh_markov

/-- The suffix consists of all coordinates past the cut, in the original order. -/
def initialSplit (n : ℕ) : (ℕ → X) ≃ᵐ (Fin n → X) × (ℕ → X) where
  toFun x := (fun j => x j.val, fun j => x (n+j))
  invFun z i := if h : i < n then z.1 ⟨i,h⟩ else z.2 (i-n)
  left_inv x := by
    funext i
    dsimp
    split
    · rfl
    · rw [Nat.add_sub_of_le (by omega : n ≤ i)]
  right_inv z := by
    apply Prod.ext
    · funext i
      simp only [dite_eq_left i.isLt]
    · funext i
      simp only [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)), Nat.add_sub_cancel_left]
  measurable_toFun := (Measurable.of_eval fun j : Fin n => measurable_pi_apply j.val).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply (n+j))
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun z : (Fin n → X) × (ℕ → X) => if h : i < n then z.1 ⟨i,h⟩ else z.2 (i-n))
    by_cases h : i < n
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd

#print axioms initialSplit
end KiwiLean.R033
