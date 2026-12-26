import KiwiLean.R033.SpliceCentered
import KiwiLean.R033.OriginalWordCylinder
import KiwiLean.R033.ConditionalStreamLaw

/-! Any centered unit-variance coefficient law supplies bounded negative
replacement words. The bound on their coefficients is chosen after
the length and is independent of the ambient polynomial degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem spliceWord_meas (L : ℕ) (κ δ D : ℝ) : MeasurableSet (spliceWord L κ δ D) := by
  apply IsClosed.measurableSet
  simp only [spliceWord,ofPred_and,ofPred_forall,kac_eval]
  exact IsClosed.inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)

theorem spliceWord_local {L : ℕ} {κ δ D : ℝ} {a b : ℕ → ℝ}
    (eq : ∀ i < 2*L, a i = b i) (h : a ∈ spliceWord L κ δ D) :
    b ∈ spliceWord L κ δ D := by
  have E : kac (2*L) b = kac (2*L) a := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eq i (mem_range.mp hi)]
  exact ⟨fun x hx => by rw [E]; exact h.1 x hx,fun i hi => by rw [←eq i hi]; exact h.2 i hi⟩

theorem centered_splice_word (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (H0 : (∫ x, x ∂ν) = 0) (H2 : (∫ x, x^2 ∂ν) = 1) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ᶠ L : ℕ in atTop, ∃ D : ℝ, 0 ≤ D ∧
      0 < (Measure.infinitePi (fun _ : ℕ => ν)).real (spliceWord L κ δ D) := by
  let ρ := ν.map (fun x : ℝ => -x)
  have mp : MeasurePreserving (fun x : ℝ => -x) ν ρ := ⟨measurable_neg,rfl⟩
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have I : Integrable (fun x : ℝ => x) ρ :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
      (H.integrable (by norm_num)).neg
  have avg : (∫ x, x ∂ρ) = 0 := by
    rw [←mp.hasLaw.integral_comp (f:=fun x : ℝ => x) aestronglyMeasurable_id]
    change (∫ x, -x ∂ν) = 0
    rw [integral_neg,H0,neg_zero]
  have nc : ∀ c : ℝ, ¬ ((fun x : ℝ => x) =ᵐ[ρ] fun _ => c) := by
    intro c e
    have old : (fun x : ℝ => x) =ᵐ[ν] fun _ => -c := by
      filter_upwards [mp.quasiMeasurePreserving.ae e] with x hx
      change -x = c at hx
      exact neg_eq_iff_eq_neg.mp hx
    have cm : (∫ x, x ∂ν) = -c := by simpa using integral_congr_ae old
    have z : -c = 0 := cm.symm.trans H0
    have ce : (fun x : ℝ => x^2) =ᵐ[ν] fun _ => (-c)^2 := by
      filter_upwards [old] with x hx
      exact congrArg (fun y : ℝ => y^2) hx
    have sq : (∫ x, x^2 ∂ν) = (-c)^2 := by simpa using integral_congr_ae ce
    rw [z,H2] at sq
    norm_num at sq
  let V := Measure.infinitePi (fun _ : ℕ => ν)
  let X := fun (i : ℕ) (u : ℕ → ℝ) => -u i
  have ind : iIndepFun (fun (j : ℕ) (u : ℕ → ℝ) => u j) V :=
    iIndepFun_infinitePi (X:=fun _ x => x) (fun _ => measurable_id)
  have ix : iIndepFun X V := ind.comp (fun _ x => -x) (fun _ => measurable_neg)
  have iid (i) : HasLaw (X i) ρ V :=
    (mp.comp (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i)).hasLaw
  obtain ⟨δ,κ,dp,kp,N,words⟩ := original_prefix_cylinder ρ I avg.ge nc X ix iid
  refine ⟨δ,κ,dp,kp,?_⟩
  filter_upwards [eventually_ge_atTop N] with L hl
  have pos := words L hl
  by_contra! h
  have zero : V (⋃ n : ℕ, spliceWord L κ δ n) = 0 := by
    apply measure_iUnion_null
    exact fun n => (measureReal_eq_zero_iff).mp
      (le_antisymm (h n (Nat.cast_nonneg _)) measureReal_nonneg)
  apply pos.ne'
  apply (measureReal_eq_zero_iff).mpr
  refine measure_mono_null ?_ zero
  intro u hu
  obtain ⟨n,hn⟩ := exists_nat_ge (∑ j ∈ range (2*L), |u j|)
  refine Set.mem_iUnion.mpr ⟨n,?_,?_⟩
  · intro x hx
    have E := hu x hx
    simp only [X,kac_eval,neg_mul,sum_neg_distrib] at E
    rw [kac_eval]
    linarith only [E]
  exact fun j hj => (single_le_sum (f:=fun i => |u i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr hj)).trans hn

#print axioms centered_splice_word
end KiwiLean.R033
