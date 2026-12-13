import KiwiLean.P5a.Mean
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Abel

/-! No ties on any horizon. The two positions are not independent.
Instead separate the last increment of their difference. -/
namespace KiwiLean.P5b
open KiwiLean.P5a MeasureTheory ProbabilityTheory Finset Filter
noncomputable section

open Classical in
def strictLis (n : ℕ) (x : ℕ → ℝ) : ℕ :=
  (range n).powerset.sup fun s ↦ if StrictMonoOn (walk x) (s : Set ℕ) then s.card else 0

theorem strict_eq {x : ℕ → ℝ} (hi : Function.Injective (walk x)) (n : ℕ) :
    strictLis n x = lis n x := by
  have he (s : Set ℕ) : StrictMonoOn (walk x) s ↔ MonotoneOn (walk x) s := by
    refine ⟨StrictMonoOn.monotoneOn,fun h i hi' j hj hij ↦ ?_⟩
    exact (h hi' hj hij.le).lt_of_ne (fun he ↦ hij.ne (hi he))
  simp only [strictLis,lis,he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem no_pair (h : IID X μ) (ha : μ.map (X 0) ≪ volume) {i j : ℕ} (hij : i ≤ j) :
    ∀ᵐ ω ∂μ, walk (sample X ω) i ≠ walk (sample X ω) (j+1) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let Y := ∑ k ∈ Ico i j, X k
  have hy : Measurable Y := by
    rw [show Y = (fun ω ↦ ∑ k ∈ Ico i j, X k ω) by funext ω; simp [Y]]
    exact Finset.measurable_sum (Ico i j) fun k _ ↦ h.meas k
  have hh : IndepFun Y (X j) μ :=
    h.indep.indepFun_finsetSum_of_notMem h.meas (by simp)
  have he := hh.map_prod_eq_prod_map_map hy.aemeasurable (h.meas j).aemeasurable
  let D := {z : ℝ × ℝ | z.2 = -z.1}
  have hd : MeasurableSet D := measurableSet_eq_fun measurable_snd measurable_fst.neg
  have hn : μ ((fun ω ↦ (Y ω,X j ω)) ⁻¹' D) = 0 := by
    rw [← Measure.map_apply (hy.prodMk (h.meas j)) hd,he,(h.law j 0).map_eq,
      Measure.prod_apply hd]
    have hz (y : ℝ) : μ.map (X 0) (Prod.mk y ⁻¹' D) = 0 :=
      ha (show volume ({-y} : Set ℝ) = 0 from measure_singleton _)
    simp only [hz,lintegral_zero]
  rw [ae_iff]
  refine measure_mono_null ?_ hn
  intro ω hω
  have hEq : walk (sample X ω) i = walk (sample X ω) (j+1) := not_not.mp hω
  change X j ω = -Y ω
  have hw : Y ω = walk (sample X ω) j - walk (sample X ω) i := by
    rw [show Y ω = ∑ k ∈ Ico i j, X k ω by simp [Y],sum_Ico_eq_sub _ hij]
    rfl
  rw [hw,hEq]
  unfold walk
  rw [sum_range_succ]
  change X j ω = -((∑ k ∈ range j, X k ω) - ((∑ k ∈ range j, X k ω) + X j ω))
  abel

theorem no_ties (h : IID X μ) (ha : μ.map (X 0) ≪ volume) :
    ∀ᵐ ω ∂μ, Function.Injective (walk (sample X ω)) := by
  have he : ∀ᵐ ω ∂μ, ∀ i j : ℕ, i < j →
      walk (sample X ω) i ≠ walk (sample X ω) j := by
    refine ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr fun j ↦ ?_)
    by_cases hij : i < j
    · cases j with
      | zero => exact (Nat.not_lt_zero i hij).elim
      | succ j => exact (no_pair h ha (Nat.le_of_lt_succ hij)).mono fun _ hw _ ↦ hw
    · exact Eventually.of_forall fun _ h' ↦ (hij h').elim
  filter_upwards [he] with ω hw i j hij
  exact le_antisymm (le_of_not_gt fun h' ↦ hw _ _ h' hij.symm)
    (le_of_not_gt fun h' ↦ hw _ _ h' hij)

theorem ae_strict_eq (h : IID X μ) (ha : μ.map (X 0) ≪ volume) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, strictLis n (sample X ω) = lis n (sample X ω) :=
  (no_ties h ha).mono fun _ hω ↦ strict_eq hω

def strictMean (X : ℕ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ :=
  ∫ ω, (strictLis n (sample X ω) : ℝ) ∂μ

theorem strictMean_eq (h : IID X μ) (ha : μ.map (X 0) ≪ volume) (n : ℕ) :
    strictMean X μ n = meanLis X μ n :=
  integral_congr_ae ((ae_strict_eq h ha).mono fun _ he ↦ congrArg Nat.cast (he n))

#print axioms no_ties
#print axioms ae_strict_eq
#print axioms strictMean_eq
end
end KiwiLean.P5b
