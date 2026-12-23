import KiwiLean.R200.OrderMean
import KiwiLean.R209.OrderProducts

namespace KiwiLean.R200

open KiwiLean.R209

noncomputable def fieldRank (p : ℕ) [NeZero p] : ZMod p ≃ Fin p :=
  (ZMod.finEquiv p).symm.toEquiv

noncomputable instance fieldOrderNonempty (p : ℕ) [NeZero p] : Nonempty (ZMod p ≃ Fin p) :=
  ⟨fieldRank p⟩

noncomputable def fieldOrderEquiv (p : ℕ) [NeZero p] : Order p ≃ (ZMod p ≃ Fin p) :=
  Equiv.equivCongr (fieldRank p).symm (Equiv.refl (Fin p))

@[simp] theorem fieldOrderEquiv_apply {p : ℕ} [NeZero p] (candidate : Order p) :
    fieldOrderEquiv p candidate = (fieldRank p).trans candidate := rfl

noncomputable def uniformFieldOrderMean {p : ℕ} [NeZero p] (reference : ZMod p ≃ Fin p) : ℝ :=
  uniformAvg (fun candidate : ZMod p ≃ Fin p => (commonOrderLength reference candidate : ℝ))

theorem uniformFieldOrderMean_le {p : ℕ} [NeZero p] (reference : ZMod p ≃ Fin p) :
    uniformFieldOrderMean reference ≤ 8 * Real.sqrt (p : ℝ) := by
  let e := fieldOrderEquiv p
  let ref : Order p := e.symm reference
  have href : e ref = reference := e.apply_symm_apply reference
  calc
    uniformFieldOrderMean reference =
        uniformAvg (fun candidate : Order p => (commonOrderLength reference (e candidate) : ℝ)) :=
      (uniformAvg_equiv e _).symm
    _ = uniformAvg (fun candidate : Order p => (commonOrderLength ref candidate : ℝ)) := by
      apply uniformAvg_congr
      intro candidate
      rw [← href]
      exact congrArg (fun n : ℕ => (n : ℝ))
        (commonOrderLength_comp_equiv (fieldRank p) ref candidate)
    _ = uniformOrderMean ref := rfl
    _ ≤ 8 * Real.sqrt (p : ℝ) := uniformOrderMean_le ref

end KiwiLean.R200
