import KiwiLean.P5d.HaarSplit
import KiwiLean.P5d.CellCount

/-! Recursive finite Haar analysis. A pair is replaced by its normalized
sum and difference. Only the sum row is transformed at the next level. -/
namespace KiwiLean.P5d.Haar
open MeasureTheory
noncomputable section

variable {m d : ℕ}

def mix (p : VectorD d × VectorD d) : VectorD d × VectorD d :=
  ((Real.sqrt 2)⁻¹ • (p.1+p.2),(Real.sqrt 2)⁻¹ • (p.1-p.2))

theorem mix_involutive : Function.Involutive (mix (d := d)) := by
  rintro ⟨x,y⟩
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Prod.ext <;> funext i <;>
    simp only [mix,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply] <;>
    field_simp <;> nlinarith only [congrArg (· * x i) hs,congrArg (· * y i) hs]

theorem mix_measurable : Measurable (mix (d := d)) := by
  unfold mix
  fun_prop

private theorem pair_map_measurable (m d : ℕ) :
    Measurable (fun p : Row m (VectorD d) × Row m (VectorD d) ↦
      (fun i ↦ (mix (p.1 i,p.2 i)).1,fun i ↦ (mix (p.1 i,p.2 i)).2)) := by
  have hm (i : Idx m) : Measurable (fun p : Row m (VectorD d) × Row m (VectorD d) ↦
      mix (p.1 i,p.2 i)) :=
    mix_measurable.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  exact (measurable_pi_iff.mpr (fun i ↦ (hm i).fst)).prodMk
    (measurable_pi_iff.mpr (fun i ↦ (hm i).snd))

def onPairs (m d : ℕ) :
    Row m (VectorD d) × Row m (VectorD d) ≃ᵐ Row m (VectorD d) × Row m (VectorD d) where
  toFun p := (fun i ↦ (mix (p.1 i,p.2 i)).1,fun i ↦ (mix (p.1 i,p.2 i)).2)
  invFun p := (fun i ↦ (mix (p.1 i,p.2 i)).1,fun i ↦ (mix (p.1 i,p.2 i)).2)
  left_inv p := Prod.ext (funext fun i ↦ congrArg Prod.fst (mix_involutive (p.1 i,p.2 i)))
    (funext fun i ↦ congrArg Prod.snd (mix_involutive (p.1 i,p.2 i)))
  right_inv p := Prod.ext (funext fun i ↦ congrArg Prod.fst (mix_involutive (p.1 i,p.2 i)))
    (funext fun i ↦ congrArg Prod.snd (mix_involutive (p.1 i,p.2 i)))
  measurable_toFun := pair_map_measurable m d
  measurable_invFun := pair_map_measurable m d

def transform (d : ℕ) : ∀ m : ℕ, Row m (VectorD d) ≃ᵐ Row m (VectorD d)
  | 0 => MeasurableEquiv.refl _
  | m+1 => (split m _).trans ((onPairs m d).trans
      ((MeasurableEquiv.prodCongr (transform d m) (MeasurableEquiv.refl _)).trans
        (split m _).symm))

def synth (w : Row m (VectorD d)) := (transform d m).symm w

theorem synth_even (w : Row (m+1) (VectorD d)) (i : Idx m) :
    synth w (even i) = (Real.sqrt 2)⁻¹ •
      (synth (fun j ↦ w (even j)) i + w (odd i)) := by
  change (transform d (m+1)).symm w (even i) = _
  rw [transform]
  exact join_even ((onPairs m d).symm
    (synth (split m _ w).1,(split m _ w).2)) i

theorem synth_odd (w : Row (m+1) (VectorD d)) (i : Idx m) :
    synth w (odd i) = (Real.sqrt 2)⁻¹ •
      (synth (fun j ↦ w (even j)) i - w (odd i)) := by
  change (transform d (m+1)).symm w (odd i) = _
  rw [transform]
  exact join_odd ((onPairs m d).symm
    (synth (split m _ w).1,(split m _ w).2)) i

theorem onPairs_preserving (m : ℕ) {μ : Measure (VectorD d)} [IsProbabilityMeasure μ]
    (h : MeasurePreserving mix (μ.prod μ) (μ.prod μ)) :
    MeasurePreserving (onPairs m d) ((iid m μ).prod (iid m μ)) ((iid m μ).prod (iid m μ)) := by
  have hp := measurePreserving_arrowProdEquivProdArrow (VectorD d) (VectorD d) (Idx m)
    (fun _ ↦ μ) (fun _ ↦ μ)
  have he := measurePreserving_pi (fun _ : Idx m ↦ μ.prod μ) (fun _ ↦ μ.prod μ)
    (f := fun _ ↦ mix) (fun _ ↦ h)
  exact hp.comp (he.comp hp.symm)

theorem transform_preserving (m : ℕ) {μ : Measure (VectorD d)} [IsProbabilityMeasure μ]
    (h : MeasurePreserving mix (μ.prod μ) (μ.prod μ)) :
    MeasurePreserving (transform d m) (iid m μ) (iid m μ) := by
  induction m with
  | zero => exact MeasurePreserving.id _
  | succ m ih =>
    have hp := split_preserving m μ
    have ht : MeasurePreserving
        (Prod.map (transform d m) (id : Row m (VectorD d) → _))
        ((iid m μ).prod (iid m μ)) ((iid m μ).prod (iid m μ)) := by
      refine ⟨ih.measurable.prodMap measurable_id,?_⟩
      rw [← Measure.map_prod_map _ _ ih.measurable measurable_id,ih.map_eq,Measure.map_id]
    rw [transform]
    exact hp.symm.comp (ht.comp ((onPairs_preserving m h).comp hp))

#print axioms transform_preserving
#print axioms synth_even
end
end KiwiLean.P5d.Haar
