import KiwiLean.R033.ForwardLikelyShave

/-! A fresh prefix has a bounded height with arbitrarily high probability. The cap may depend on the fixed prefix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initial_fresh_cap (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (k : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ (B : ℝ) (H : Set (DyadicWorld F)), 0 < B ∧ W.real Hᶜ ≤ ε ∧
      ∀ x ∈ H, ∀ sg, initialHeight F (firstDyadSite k+2) k sg x ≤ B := by
  obtain ⟨_,_,pay⟩ := physical_cut_posterior F
  let h := firstDyadSite k + 2
  let g := initialHeight F h k
  let C := fun sg => ∫ x, g sg x ∂W
  let B := 1 + 2 * max |C true| |C false| / ε
  have bp : 0 < B := by unfold B; positivity
  let E := fun sg => {x | B ≤ g sg x}
  have each (sg : Bool) : W.real (E sg) ≤ ε/2 := by
    have int : Integrable (g sg) W :=
      (pay W ind noise h (by unfold h; omega) _ (escapeWindow_nonempty h) (escapeWindow_band h)
        (fun _ => 0) (fun _ => 0) continuous_const continuous_const
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) sg k).1
    have nn (x) : 0 ≤ g sg x := by
      unfold g initialHeight physicalCutHeight
      exact cutHeight_nonneg _ _ _ _ (fun i _ =>
        mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..))
    have step : B * W.real (E sg) ≤ C sg :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn) int B
    have le : C sg ≤ max |C true| |C false| := (le_abs_self _).trans (by
      cases sg
      · exact le_max_right ..
      · exact le_max_left ..)
    apply le_of_mul_le_mul_left _ bp
    refine step.trans (le.trans ?_)
    unfold B
    field_simp
    linarith
  refine ⟨B,(E true ∪ E false)ᶜ,bp,?_,?_⟩
  · rw [compl_compl]
    exact (measureReal_union_le ..).trans ((add_le_add (each true) (each false)).trans
      (by linarith))
  intro x hx sg
  apply le_of_not_ge
  intro bad
  exact hx (by
    cases sg
    · exact Or.inr bad
    · exact Or.inl bad)

#print axioms initial_fresh_cap
end KiwiLean.R033
