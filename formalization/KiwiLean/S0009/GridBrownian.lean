import Mathlib.Probability.BrownianMotion.Basic

/-! Independent standard Gaussian increments of a Brownian motion on a uniform grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Grid


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ} {K : ℕ}

def gridTime (K j : ℕ) : ℝ≥0 := j / (K:ℝ≥0)

def increment (X : ℝ≥0 → Ω → ℝ) (i : Fin K) (ω : Ω) : ℝ :=
  √(K:ℝ) * (X (gridTime K (i.val+1)) ω - X (gridTime K i.val) ω)

lemma increment_indep (B : IsBrownianReal X P) :
    iIndepFun (increment (K := K) X) P := by
  let t (i : Fin (K+1)) := gridTime K i.val
  have ht : Monotone t := by
    intro i j h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  exact (B.toIsPreBrownianReal.hasIndepIncrements K t ht).comp
    (fun _ x => √(K:ℝ) * x) (fun _ => by fun_prop)

lemma increment_law (B : IsBrownianReal X P) (i : Fin K) :
    HasLaw (increment X i) (gaussianReal 0 1) P := by
  have kp : 0 < K := i.pos
  have h := gaussianReal_const_mul
    (B.toIsPreBrownianReal.hasLaw_sub (gridTime K (i.val+1)) (gridTime K i.val)) (√(K:ℝ))
  have E : (NNReal.mk ((√(K:ℝ)) ^ 2) (sq_nonneg _)) *
      nndist (gridTime K (i.val+1)).1 (gridTime K i.val).1 = 1 := by
    apply NNReal.eq
    change (√(K:ℝ))^2 * dist (↑(gridTime K (i.val+1)) : ℝ) (↑(gridTime K i.val) : ℝ) = 1
    rw [Real.dist_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
    unfold gridTime
    rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]
    rw [abs_of_nonneg (by positivity)]
    field_simp
  rw [E, mul_zero] at h
  exact h

end Grid

end KiwiLean.S0009
