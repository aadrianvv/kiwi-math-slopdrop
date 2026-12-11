import KiwiLean.Wave5_6Continuation.ShiftKernel

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal BigOperators

theorem append_cons_first {m r : ℕ} (x : Tape m) (t : I) (y : Tape r)
    (i : Fin (m+1)) :
    Fin.append x (tapeCons t y) ⟨i.val,by have := i.isLt; omega⟩ = tapeSnoc x t i := by
  rw [tapeCons,Fin.append_right_cons]
  change Fin.append (tapeSnoc x t) y _ = _
  exact Fin.append_left (tapeSnoc x t) y i

theorem append_cons_step {m r : ℕ} (x : Tape m) (t : I) (y : Tape r)
    (i : Fin (m+r)) :
    Fin.append x (tapeCons t y) ⟨i.val+1,by have := i.isLt; omega⟩ =
        Fin.append (takeStep (x,t)) y i := by
  rw [tapeCons,Fin.append_right_cons]
  change Fin.append (tapeSnoc x t) y _ = _
  by_cases hi : i.val < m
  · have hI : i = Fin.castAdd r (⟨i.val,hi⟩ : Fin m) := Fin.ext rfl
    conv_rhs => rw [hI,Fin.append_left]
    exact Fin.append_left (tapeSnoc x t) y (Fin.succ ⟨i.val,hi⟩)
  · let j : Fin r := ⟨i.val-m,by have := i.isLt; omega⟩
    have hI : i = Fin.natAdd m j := Fin.ext (by change i.val = m+(i.val-m); omega)
    rw [hI]
    convert (Fin.append_right (tapeSnoc x t) y j).trans (Fin.append_right (takeStep (x,t)) y j).symm using 1
    congr 1
    exact Fin.ext (by have := j.isLt; change m+j.val+1=m+1+j.val; omega)

theorem windowEnd_cons {m r : ℕ} (x : Tape m) (t : I) (y : Tape r) :
    windowEnd x (tapeCons t y) = windowEnd (takeStep (x,t)) y := by
  funext i
  unfold windowEnd slide
  convert append_cons_step x t y ⟨r+i.val,by have := i.isLt; omega⟩ using 1
  congr 1
  exact Fin.ext (by change r+1+i.val=r+i.val+1; omega)

theorem windowProd_cons {m r : ℕ} (w : Tape (m+1) → ℂ) (x : Tape m) (t : I) (y : Tape r) :
    windowProd w x (tapeCons t y) = w (tapeSnoc x t) * windowProd w (takeStep (x,t)) y := by
  unfold windowProd
  rw [Fin.prod_univ_succ]
  congr 1
  · exact congrArg w (funext fun i => by simpa only [slide,Fin.val_zero,zero_add] using append_cons_first x t y i)
  · apply Finset.prod_congr rfl
    intro j _
    apply congrArg w
    funext i
    unfold slide
    convert append_cons_step x t y ⟨j.val+i.val,by have := i.isLt; have := j.isLt; omega⟩ using 1
    congr 1
    exact Fin.ext (by change j.val+1+i.val=j.val+i.val+1; omega)

theorem tape_integral_cons {r : ℕ} (F : Tape (r+1) → ℂ)
    (hF : Integrable F (volume : Measure (Tape (r+1)))) :
    (∫ y, F y) = ∫ t : I, ∫ y : Tape r, F (tapeCons t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => I) 0).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (r+1) => I) 0).symm
  have he' (p : I × Tape r) : e p = tapeCons p.1 p.2 := by
    funext i
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,tapeCons,cast_eq]
  have hI : Integrable (F ∘ e) ((volume : Measure I).prod (volume : Measure (Tape r))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hF
  calc (∫ y, F y) = ∫ p : I × Tape r, F (e p)
        ∂((volume : Measure I).prod (volume : Measure (Tape r))) := by
          exact (he.integral_comp' F).symm
       _ = ∫ t : I, ∫ y : Tape r, F (tapeCons t y) := by
          rw [integral_prod (fun p => F (e p)) hI]
          simp_rw [he']

theorem measurable_window_integrand {m r : ℕ} {w : Tape (m+1) → ℂ} (hw : Measurable w)
    (f : BM (Tape m)) (x : Tape m) :
    Measurable (fun y : Tape r => windowProd w x y * f.val (windowEnd x y)) := by
  have he : Measurable (fun y : Tape r => (x,y)) := measurable_const.prodMk measurable_id
  exact (measurable_windowProd hw |>.comp he).mul
    ((BM.measurable f).comp ((measurable_slide_append r (by omega)).comp he))

/-- The actual transfer-operator powers are the corresponding cube
integrals, with no transfer identity supplied as a premise. -/
theorem shiftOp_pow_apply {m : ℕ} (w : Tape (m+1) → ℂ) (hw : Measurable w)
    (hwb : ∀ a, ‖w a‖ ≤ 1) (r : ℕ) (f : BM (Tape m)) (x : Tape m) :
    ((shiftOp w hw hwb ^ r) f).val x =
      ∫ y : Tape r, windowProd w x y * f.val (windowEnd x y) := by
  induction r generalizing x with
  | zero =>
    have H (y : Tape 0) : windowEnd x y = x := funext fun i => by
      unfold windowEnd slide
      rw [show (⟨0+i.val, _⟩ : Fin (m+0)) = Fin.castAdd 0 i from Fin.ext (by simp)]
      exact Fin.append_left x y i
    simp only [pow_zero,one_apply_eq_self,H,windowProd,Fin.prod_univ_zero,one_mul,integral_const]
    simp [measureReal_def]
  | succ r ih =>
    erw [pow_succ',mul_apply_eq_comp,shiftOp_apply]
    have hI : Integrable (fun y : Tape (r+1) => windowProd w x y * f.val (windowEnd x y)) volume := by
      apply Integrable.of_bound (measurable_window_integrand hw f x).aestronglyMeasurable ‖f‖
      apply Filter.Eventually.of_forall
      intro y
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_windowProd hwb x y)).trans (BM.bound f _)
    rw [tape_integral_cons _ hI]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    erw [ih]
    simp_rw [windowEnd_cons,windowProd_cons,mul_assoc,integral_const_mul]

theorem shiftOp_full_kernel {m : ℕ} (w : Tape (m+1) → ℂ) (hw : Measurable w)
    (hwb : ∀ a, ‖w a‖ ≤ 1) :
    shiftOp w hw hwb ^ m =
      kernelOperator (volume : Measure (Tape m)) (fun p => windowProd w p.1 p.2)
        (measurable_windowProd hw) (fun p => norm_windowProd hwb p.1 p.2) Prod.snd measurable_snd := by
  ext f x
  change ((shiftOp w hw hwb ^ m) f).val x = ∫ y : Tape m, windowProd w x y * f.val y
  rw [shiftOp_pow_apply]
  simp_rw [windowEnd_same]

#print axioms shiftOp_full_kernel
end
end KiwiLean.Wave5_6.Continuation
