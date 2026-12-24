import KiwiLean.R404.ReservoirProductInversion

/-! Exterior code indices can be matched with the chosen ordered
reservoir indices without changing any exact product count. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical BigOperators ProbabilityTheory

namespace KiwiLean.R404

theorem reservoirProductMass_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (P : κ → Measure ℕ) [∀ j, IsProbabilityMeasure (P j)] (n : ℕ) :
    reservoirProductMass (fun i => P (e i)) n = reservoirProductMass P n := by
  let F := MeasurableEquiv.piCongrLeft (fun _ : κ => ℕ) e
  have hm := measurePreserving_piCongrLeft (α := fun _ : κ => ℕ) P e
  let A : Set (κ → ℕ) := {y | reservoirVolume y = n}
  have hA : MeasurableSet A := (to_countable _).measurableSet
  have hF (x : ι → ℕ) : reservoirVolume (F x) = reservoirVolume x := by
    have H := e.sum_comp (F x)
    have hfx (i : ι) : (F x) (e i) = x i :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => ℕ) e x i
    simpa only [reservoirVolume,hfx] using H.symm
  have he : F ⁻¹' A = {x : ι → ℕ | reservoirVolume x = n} := by
    ext x
    change reservoirVolume (F x) = n ↔ reservoirVolume x = n
    rw [hF]
  rw [reservoirProductMass,← he, ← map_measureReal_apply hm.measurable hA,hm.map_eq]
  rfl

#print axioms reservoirProductMass_reindex
end KiwiLean.R404
