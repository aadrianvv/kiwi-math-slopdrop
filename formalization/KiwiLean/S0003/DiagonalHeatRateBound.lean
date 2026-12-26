import KiwiLean.S0003.ResolventDiagonalHeat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

namespace KiwiLean.S0003
open Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {ι : Type*} {E : ι→Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- The derivative multiplier is uniformly bounded at positive physical time,
even for an unbounded actual spectrum. -/
theorem heat_rate_bound {r t : ℝ} (hr : 0≤r) (ht : 0<t) :
    |(-r)*Real.exp (-r*t)|≤1/t := by
  have H := Real.mul_exp_neg_le_exp_neg_one (r*t)
  have he : Real.exp (-1:ℝ)≤1 := Real.exp_le_one_iff.mpr (by norm_num)
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (Real.exp_pos _).le)]
  rw [show -((-r)*Real.exp (-r*t)) = r*Real.exp (-r*t) by ring]
  apply (le_div_iff₀ ht).mpr
  calc
    (r*Real.exp (-r*t))*t=(r*t)*Real.exp (-(r*t)) := by ring_nf
    _ ≤ Real.exp (-1:ℝ) := H
    _ ≤ 1 := he

/-- All differentiated coordinates form one actual square-summable vector. -/
def diagonalHeatVelocity (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (t : ℝ) (ht : 0<t)
    (x : lp E 2) : lp E 2 :=
  ⟨fun i=> ((-rate i)*Real.exp (-(rate i)*t)) • x i,
    (lp.memℓp ((1/t) • x)).mono' fun i => by
      change ‖((-rate i)*Real.exp (-(rate i)*t)) • x i‖≤‖(1/t:ℝ) • x i‖
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/t)]
      exact mul_le_mul_of_nonneg_right (heat_rate_bound (hr i) ht) (norm_nonneg _)⟩

/-- The genuine velocity vector obeys the positive-time operator bound. -/
theorem diagonalHeatVelocity_norm (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (t : ℝ) (ht : 0<t)
    (x : lp E 2) : ‖diagonalHeatVelocity rate hr t ht x‖≤(1/t)*‖x‖ := by
  calc
    ‖diagonalHeatVelocity rate hr t ht x‖≤‖(1/t:ℝ) • x‖ := by
      apply lp.norm_mono (p:=2) (by norm_num)
      intro i
      change ‖((-rate i)*Real.exp (-(rate i)*t)) • x i‖≤‖(1/t:ℝ) • x i‖
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/t)]
      exact mul_le_mul_of_nonneg_right (heat_rate_bound (hr i) ht) (norm_nonneg _)
    _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/t)]

/-- On a positive-time interval all scalar heat factors have a common
Lipschitz bound, independent of the spectral coordinate. -/
theorem heat_factor_lipschitz {r a t s : ℝ} (hr : 0≤r) (ha : 0<a)
    (ht : a≤t) (hs : a≤s) :
    |Real.exp (-r*t)-Real.exp (-r*s)|≤(1/a)*|t-s| := by
  have H : ∀ z ∈ Ici a, HasDerivWithinAt (fun z:ℝ=>Real.exp (-r*z))
      ((-r)*Real.exp (-r*z)) (Ici a) z := by
    intro z _
    exact (((hasDerivAt_id' z).const_mul (-r)).exp.congr_deriv (by ring)).hasDerivWithinAt
  have B : ∀ z ∈ Ici a, ‖(-r)*Real.exp (-r*z)‖≤1/a := by
    intro z hz
    rw [Real.norm_eq_abs]
    have hz' : a≤z := mem_Ici.mp hz
    have p : 0<z := ha.trans_le hz
    exact (heat_rate_bound hr p).trans (one_div_le_one_div_of_le ha hz')
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le H B (convex_Ici a) (mem_Ici.mpr hs) (mem_Ici.mpr ht)

#print axioms heat_rate_bound
#print axioms diagonalHeatVelocity_norm
#print axioms heat_factor_lipschitz
end
end KiwiLean.S0003
