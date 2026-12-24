import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Weighted denominator truncation for the exact spine averaging operator.
Only the finite sample calculation is used here, allowing arbitrary
Galton–Watson laws at the subsequent probabilistic layer. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {ι : Type*}

/-- The weighted Cauchy–Schwarz quotient, for positive total weight. -/
theorem weighted_ratio_cs (I : Finset ι) (w g : ι→ℝ)
    (hw : ∀ i∈I,0≤w i) (hpos : 0<∑ i∈I,w i) :
    (∑ i∈I,w i*g i)^2/(∑ i∈I,w i) ≤ ∑ i∈I,w i*(g i)^2 := by
  have H := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*g i)
  have e₁ : ∑ i∈I, Real.sqrt (w i)*(Real.sqrt (w i)*g i)=∑ i∈I,w i*g i := by
    apply Finset.sum_congr rfl
    intro i hi; rw [← mul_assoc,Real.mul_self_sqrt (hw i hi)]
  have e₂ : ∑ i∈I,(Real.sqrt (w i))^2=∑ i∈I,w i := Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have e₃ : ∑ i∈I,(Real.sqrt (w i)*g i)^2=∑ i∈I,w i*(g i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi; rw [mul_pow,Real.sq_sqrt (hw i hi)]
  rw [e₁,e₂,e₃] at H
  exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using H)

/-- On a small denominator, every summand is charged only if the other
weights alone have small total. The large-denominator part uses the
centered numerator. -/
theorem weighted_ratio_truncate [DecidableEq ι] (I : Finset ι) (w g : ι→ℝ) (a : ℝ)
    (ha : 0<a) (hw : ∀ i∈I,0≤w i) (hpos : 0<∑ i∈I,w i) :
    (∑ i∈I,w i*g i)^2/(∑ i∈I,w i) ≤
      (∑ i∈I,w i*g i)^2/a + ∑ i∈I, if (∑ j∈I.erase i,w j)<a then w i*(g i)^2 else 0 := by
  by_cases h : a≤∑ i∈I,w i
  · have H := div_le_div_of_nonneg_left (sq_nonneg (∑ i∈I,w i*g i)) ha h
    apply H.trans
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => by split <;> positivity)
  · have hlt : ∑ i∈I,w i<a := lt_of_not_ge h
    have H := weighted_ratio_cs I w g hw hpos
    have e : (∑ i∈I, if (∑ j∈I.erase i,w j)<a then w i*(g i)^2 else 0)=∑ i∈I,w i*(g i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have H' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i I) (fun j hj _ => hw j hj)
      simp only [H'.trans_lt hlt,ite_true]
    rw [e]
    exact H.trans (le_add_of_nonneg_left (by positivity))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Direct expected truncation inequality for actual random weights and
observables, in extended nonnegative expectation. The inputs needed in the
next layer are exactly the centered second moment and independent-other
small-denominator estimates. -/
theorem expected_weighted_ratio_truncate [DecidableEq ι] (P : Measure Ω) (I : Finset ι)
    (W G : ι→Ω→ℝ) (hW : ∀ i, Measurable (W i)) (hG : ∀ i, Measurable (G i))
    (a : ℝ) (ha : 0<a)
    (hWp : ∀ᵐ ω ∂P, ∀ i∈I,0≤W i ω) (hpos : ∀ᵐ ω ∂P,0<∑ i∈I,W i ω) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/(∑ i∈I,W i ω)) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/a) ∂P) +
      ∑ i∈I, ∫⁻ ω, (if (∑ j∈I.erase i,W j ω)<a then ENNReal.ofReal (W i ω*(G i ω)^2) else 0) ∂P := by
  let f (ω : Ω) := ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/a)
  let b (i : ι) (ω : Ω) := if (∑ j∈I.erase i,W j ω)<a then ENNReal.ofReal (W i ω*(G i ω)^2) else 0
  have hf : Measurable f := by unfold f; fun_prop
  have hb (i : ι) : Measurable (b i) := by unfold b; fun_prop
  have H : ∀ᵐ ω ∂P, ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/(∑ i∈I,W i ω)) ≤ f ω+∑ i∈I,b i ω := by
    filter_upwards [hWp,hpos] with ω hw hp
    have H := ENNReal.ofReal_le_ofReal (weighted_ratio_truncate I (fun i=>W i ω) (fun i=>G i ω) a ha hw hp)
    have hb' (i : ι) (hi : i∈I) : 0≤(if (∑ j∈I.erase i,W j ω)<a then W i ω*(G i ω)^2 else 0) := by split <;> positivity
    rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg hb'),ENNReal.ofReal_sum_of_nonneg hb'] at H
    exact H.trans (by unfold f b; simp only [apply_ite,ENNReal.ofReal_zero])
  calc
    _ ≤ ∫⁻ ω, f ω+∑ i∈I,b i ω ∂P := lintegral_mono_ae H
    _ = _ := by rw [lintegral_add_left hf,lintegral_finsetSum _ (fun i _ => hb i)]

#print axioms weighted_ratio_cs
#print axioms weighted_ratio_truncate
#print axioms expected_weighted_ratio_truncate
end
end KiwiLean.S0012
