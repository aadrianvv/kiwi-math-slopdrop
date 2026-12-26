import KiwiLean.R033.InitialReplace

/-! A refreshed sample that still survives has conditional law dominated by the original conditioned law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initialRefresh_price (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (k : ℕ) {A U : Set (DyadicWorld F)} (ma : MeasurableSet A) (mu : MeasurableSet U) :
    let V := ProbabilityTheory.cond W A
    let R := Function.uncurry (initialReplace (F:=F) k)
    (V.prod W).real (R ⁻¹' (A ∩ U)) ≤ V.real U := by
  intro V R
  have pres : MeasurePreserving R (W.prod W) W := initialReplace_preserving W ind k
  have law : V.prod W = (W A)⁻¹ • (W.prod W).restrict (A ×ˢ univ) := by
    unfold V ProbabilityTheory.cond
    rw [Measure.prod_smul_left,←Measure.prod_restrict,Measure.restrict_univ]
  apply ENNReal.toReal_mono (measure_ne_top V U)
  rw [law,Measure.smul_apply,smul_eq_mul,cond_apply' mu,←pres.measure_preimage (ma.inter mu).nullMeasurableSet]
  exact mul_le_mul_right (Measure.restrict_le_self _) _

theorem initialRefresh_union (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (k : ℕ) {A U T H D : Set (DyadicWorld F)} (ma : MeasurableSet A) (mu : MeasurableSet U)
    (pos : W A ≠ 0)
    (agree : ∀ z ∈ U, z ∈ T → ∀ x ∈ H,
      (initialReplace k z x ∈ A → initialReplace k z x ∈ U) →
      (initialReplace k z x ∈ A ↔ initialReplace k z x ∈ D)) :
    let V := ProbabilityTheory.cond W A
    let R := Function.uncurry (initialReplace (F:=F) k)
    (V.prod W).real (R ⁻¹' (A ∆ D)) ≤ V.real Uᶜ + V.real Tᶜ + W.real Hᶜ + V.real Uᶜ := by
  intro V R
  let : IsProbabilityMeasure V := cond_isProbabilityMeasure pos
  let P := V.prod W
  have sub : R ⁻¹' (A ∆ D) ⊆ (Uᶜ ×ˢ univ) ∪ (Tᶜ ×ˢ univ) ∪
      (univ ×ˢ Hᶜ) ∪ (R ⁻¹' (A ∩ Uᶜ)) := by
    rintro ⟨z,x⟩ h
    by_contra hn
    simp only [mem_union,mem_prod,mem_univ,and_true,true_and,mem_preimage,mem_inter_iff,
      mem_compl_iff,not_or,not_not,not_and,R,Function.uncurry] at hn
    have eq := agree z hn.1.1.1 hn.1.1.2 x hn.1.2 hn.2
    simp only [mem_preimage,mem_symmDiff,R,Function.uncurry] at h
    tauto
  have result := (measureReal_mono (μ:=P) sub).trans
    ((measureReal_union_le ..).trans (add_le_add
      ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
      (initialRefresh_price W ind k ma mu.compl)))
  simp only [P,measureReal_prod_prod,probReal_univ,mul_one,one_mul] at result
  exact result

#print axioms initialRefresh_union
end KiwiLean.R033
