import KiwiLean.R404.FiniteBernoulliMonotoneWeights
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ConditionalProbability

/-! R404: realize the explicit finite transport matrix as an actual
measure coupling. Conditioning the Bernoulli product on a positive
downward event has an ordered coupling with the unconditioned law. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical BigOperators ProbabilityTheory

namespace KiwiLean.R404

section Atomic

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

def atomicWeightMeasure (w : α → ℝ) : Measure α :=
  ∑ x, ENNReal.ofReal (w x) • Measure.dirac x

theorem atomicWeightMeasure_apply (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (S : Set α) :
    atomicWeightMeasure w S = ENNReal.ofReal (eventWeight w S) := by
  rw [atomicWeightMeasure, Measure.finsetSum_apply, eventWeight,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => by by_cases h : x ∈ S <;> simp [h,hw])]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  by_cases h : x ∈ S <;> simp [h]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem eventWeight_singleton (w : α → ℝ) (x : α) : eventWeight w {x} = w x := by
  simp [eventWeight]

theorem weightedCoupling_to_measure {u v : α → ℝ} {R : α → α → Prop}
    (h : WeightedCoupling u v R) :
    ∃ γ : Measure (α × α), Measure.map Prod.fst γ = atomicWeightMeasure u ∧
      Measure.map Prod.snd γ = atomicWeightMeasure v ∧ ∀ᵐ z ∂γ, R z.1 z.2 := by
  obtain ⟨q,hq₀,hrow,hcol,hR⟩ := h
  let w (z : α × α) := q z.1 z.2
  have hw (z) : 0 ≤ w z := hq₀ .. 
  have hu (x) : 0 ≤ u x := (hrow x).le.trans' (Finset.sum_nonneg fun y _ => hq₀ x y)
  have hv (y) : 0 ≤ v y := (hcol y).le.trans' (Finset.sum_nonneg fun x _ => hq₀ x y)
  refine ⟨atomicWeightMeasure w,?_,?_,?_⟩
  · apply Measure.ext_of_singleton
    intro x
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
      atomicWeightMeasure_apply w hw, atomicWeightMeasure_apply u hu,eventWeight_singleton]
    congr 1
    rw [eventWeight, Fintype.sum_prod_type]
    have h' (a) : (∑ b, if (a,b) ∈ Prod.fst ⁻¹' ({x} : Set α) then w (a,b) else 0) =
        if a = x then u a else 0 := by
      by_cases ha : a = x <;> simp [w,ha,hrow]
    simp_rw [h']
    simp
  · apply Measure.ext_of_singleton
    intro y
    rw [Measure.map_apply measurable_snd (measurableSet_singleton y),
      atomicWeightMeasure_apply w hw, atomicWeightMeasure_apply v hv,eventWeight_singleton]
    congr 1
    rw [eventWeight,Fintype.sum_prod_type,Finset.sum_comm]
    have h' (b) : (∑ a, if (a,b) ∈ Prod.snd ⁻¹' ({y} : Set α) then w (a,b) else 0) =
        if b = y then v b else 0 := by
      by_cases hb : b = y <;> simp [w,hb,hcol]
    simp_rw [h']
    simp
  · rw [ae_iff,atomicWeightMeasure_apply w hw]
    have he : eventWeight w {z | ¬R z.1 z.2} = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : R z.1 z.2
      · simp [h]
      · have hz : w z = 0 := le_antisymm (le_of_not_gt fun h' => h (hR _ _ h')) (hw z)
        simp [hz]
    rw [he,ENNReal.ofReal_zero]

end Atomic

def finiteColorLaw {α : Type*} [Fintype α] (p : Set.Icc (0 : ℝ) 1) :
    Measure (α → Bool) :=
  Measure.infinitePi (fun _ : α => bernoulliMeasure true false p)

instance {α : Type*} [Fintype α] (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (finiteColorLaw (α := α) p) := by
  unfold finiteColorLaw
  infer_instance

theorem finiteColorLaw_eq_atomic {α : Type*} [Fintype α] (p : Set.Icc (0 : ℝ) 1) :
    finiteColorLaw (α := α) p = atomicWeightMeasure (colorWeight (p : ℝ)) := by
  apply Measure.ext_of_singleton
  intro x
  rw [atomicWeightMeasure_apply _ (colorWeight_nonneg p.property.1 p.property.2),
    eventWeight_singleton, finiteColorLaw, Measure.infinitePi_eq_pi, Measure.pi_singleton]
  unfold colorWeight
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by
    cases x i <;> simp [boolWeight,p.property.1,sub_nonneg.mpr p.property.2])]
  apply Finset.prod_congr rfl
  intro i _
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
  apply congrArg ENNReal.ofReal
  cases x i with
  | false =>
    exact bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton _) (by simp) (by simp)
  | true =>
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton _) (by simp) (by simp)

theorem finiteColorLaw_cond_eq_atomic {α : Type*} [Fintype α]
    (p : Set.Icc (0 : ℝ) 1) (S : Set (α → Bool)) (hS : finiteColorLaw p S ≠ 0) :
    (finiteColorLaw p)[|S] = atomicWeightMeasure (condWeight (colorWeight (p : ℝ)) S) := by
  let w : (α → Bool) → ℝ := colorWeight (p : ℝ)
  let μ : Measure (α → Bool) := finiteColorLaw p
  let m := eventWeight w S
  have hw (x) : 0 ≤ w x := colorWeight_nonneg p.property.1 p.property.2 x
  have hs : MeasurableSet S := (Set.to_countable _).measurableSet
  have hμ : μ = atomicWeightMeasure w := finiteColorLaw_eq_atomic p
  have hmass : μ S = ENNReal.ofReal m := by rw [hμ,atomicWeightMeasure_apply _ hw]
  have hm : 0 < m := by
    by_contra hn
    have hh := hmass.trans (ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hn))
    exact hS hh
  have hv (x) : 0 ≤ condWeight w S x := by
    change 0 ≤ if m = 0 then w x else if x ∈ S then w x/m else 0
    rw [ite_eq_right hm.ne']
    split_ifs
    · exact div_nonneg (hw x) hm.le
    · exact le_rfl
  apply Measure.ext_of_singleton
  intro x
  change μ[|S] {x} = _
  rw [cond_apply hs, hmass, atomicWeightMeasure_apply _ hv, eventWeight_singleton]
  change _ = ENNReal.ofReal (if m = 0 then w x else if x ∈ S then w x/m else 0)
  rw [ite_eq_right hm.ne']
  by_cases hx : x ∈ S
  · have he : S ∩ {x} = {x} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)
    rw [he,hμ,atomicWeightMeasure_apply _ hw,eventWeight_singleton,ite_eq_left hx,
      ENNReal.ofReal_div_of_pos hm, div_eq_mul_inv, mul_comm]
  · have he : S ∩ {x} = ∅ := by simp [hx]
    simp [he,hx]

/-- Product Bernoulli conditioned on a positive decreasing event is
coupled below the original law, with exact finite product marginals. -/
theorem finiteColorLaw_monotone_coupling {α : Type*} [Fintype α]
    (p : Set.Icc (0 : ℝ) 1) (S : Set (α → Bool)) (hS : finiteColorLaw p S ≠ 0)
    (hdown : DownwardColors S) :
    ∃ γ : Measure ((α → Bool) × (α → Bool)), IsProbabilityMeasure γ ∧
      Measure.map Prod.fst γ = finiteColorLaw p ∧
      Measure.map Prod.snd γ = (finiteColorLaw p)[|S] ∧
      ∀ᵐ z ∂γ, colorBelow z.1 z.2 := by
  obtain ⟨γ,hfirst,hsecond,hmon⟩ := weightedCoupling_to_measure
    (weightedCoupling_color p.property.1 p.property.2 S hdown)
  rw [← finiteColorLaw_eq_atomic p] at hfirst
  rw [← finiteColorLaw_cond_eq_atomic p S hS] at hsecond
  have hp : IsProbabilityMeasure (Measure.map Prod.fst γ) := hfirst ▸ inferInstance
  have hγ := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp hp
  exact ⟨γ,hγ,hfirst,hsecond,hmon⟩

#print axioms finiteColorLaw_monotone_coupling

end KiwiLean.R404
