import KiwiLean.Wave5_6Continuation.ShiftPower

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal BigOperators

def volumeAverage (m : ℕ) : BM (Tape m) →L[ℂ] ℂ :=
  let L : BM (Tape m) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f.val x
      map_add' := by
        intro f g
        apply integral_add
        all_goals
          first | exact Integrable.of_bound (BM.measurable f).aestronglyMeasurable ‖f‖
                    (Filter.Eventually.of_forall (BM.bound f))
                | exact Integrable.of_bound (BM.measurable g).aestronglyMeasurable ‖g‖
                    (Filter.Eventually.of_forall (BM.bound g))
      map_smul' := fun c f => integral_const_mul c (fun x => f.val x) }
  L.mkContinuous 1 (fun f => by
    change ‖∫ x, f.val x‖ ≤ 1 * ‖f‖
    simpa using norm_integral_le_of_norm_le_const (μ:=(volume : Measure (Tape m)))
      (Filter.Eventually.of_forall (BM.bound f)))

def ones (m : ℕ) : BM (Tape m) := BM.ofBound (fun _ => 1) measurable_const 1 (by simp)

theorem tape_integral_append {m r : ℕ} (F : Tape (m+r) → ℂ)
    (hF : Integrable F (volume : Measure (Tape (m+r)))) :
    (∫ a, F a) = ∫ x : Tape m, ∫ y : Tape r, F (Fin.append x y) := by
  let e1 := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin r => I)).symm
  let e2 := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+r) => I) finSumFinEquiv
  let e := e1.trans e2
  have he1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin r => I)
  have he2 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m+r) => I)
    (finSumFinEquiv : (Fin m ⊕ Fin r) ≃ Fin (m+r))
  have he : MeasurePreserving e ((volume : Measure (Tape m)).prod (volume : Measure (Tape r))) volume :=
    he2.comp he1
  have hI : Integrable (F ∘ e) ((volume : Measure (Tape m)).prod (volume : Measure (Tape r))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hF
  have hE (p : Tape m × Tape r) : e p = Fin.append p.1 p.2 := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      have H := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => I)
        (finSumFinEquiv : (Fin m ⊕ Fin r) ≃ Fin (m+r)) (e1 p) (.inl i)
      change e2 (e1 p) (Fin.castAdd r i) = p.1 i at H
      exact H.trans (Fin.append_left _ _ _).symm
    · intro i
      have H := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => I)
        (finSumFinEquiv : (Fin m ⊕ Fin r) ≃ Fin (m+r)) (e1 p) (.inr i)
      change e2 (e1 p) (Fin.natAdd m i) = p.2 i at H
      exact H.trans (Fin.append_right _ _ _).symm
  calc (∫ a, F a) = ∫ p : Tape m × Tape r, F (e p)
        ∂((volume : Measure (Tape m)).prod (volume : Measure (Tape r))) :=
          (he.integral_comp' F).symm
       _ = ∫ x : Tape m, ∫ y : Tape r, F (Fin.append x y) := by
          rw [integral_prod (fun p => F (e p)) hI]
          simp_rw [hE]

def tapeWeight {m r : ℕ} (w : Tape (m+1) → ℂ) (a : Tape (m+r)) : ℂ :=
  ∏ j : Fin r, w (slide a j.val (by have := j.isLt; omega))

theorem measurable_tapeWeight {m r : ℕ} {w : Tape (m+1) → ℂ} (hw : Measurable w) :
    Measurable (tapeWeight (r:=r) w) := by
  unfold tapeWeight
  apply Finset.measurable_prod
  intro j _
  apply hw.comp
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply _

theorem norm_tapeWeight {m r : ℕ} {w : Tape (m+1) → ℂ} (h : ∀ a, ‖w a‖ ≤ 1)
    (a : Tape (m+r)) : ‖tapeWeight w a‖ ≤ 1 := by
  rw [tapeWeight,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _)

theorem shift_moment {m : ℕ} (w : Tape (m+1) → ℂ) (hw : Measurable w) (hwb : ∀ a, ‖w a‖ ≤ 1)
    (r : ℕ) : volumeAverage m ((shiftOp w hw hwb ^ r) (ones m)) =
      ∫ a : Tape (m+r), tapeWeight w a := by
  change (∫ x : Tape m, ((shiftOp w hw hwb ^ r) (ones m)).val x) = _
  rw [tape_integral_append _ (Integrable.of_bound (measurable_tapeWeight hw).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_tapeWeight hwb)))]
  simp_rw [shiftOp_pow_apply,show ∀ x : Tape m, (ones m).val x = 1 from fun _ => rfl,mul_one]
  rfl

#print axioms shift_moment
end
end KiwiLean.Wave5_6.Continuation
