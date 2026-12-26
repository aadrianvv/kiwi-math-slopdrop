import KiwiLean.R406.FactorRays
import Mathlib.Analysis.Complex.RealDeriv

/-! A repeated entry in the ordered product would force zero derivative on the real axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

omit h in
theorem double_bound {i j : ℕ} (ne : i ≠ j) (e : E i = E j) {t : ℝ} (tp : 0 ≤ t) :
    ‖g t / g 0‖ ≤ (|t - E i| / E i)^2 * ‖g (-(t:ℂ)) / g 0‖ := by
  let A (k : ℕ) := ‖1 - (t:ℂ) / E k‖
  let B (k : ℕ) := ‖1 - -(t:ℂ) / E k‖
  have Bval (k : ℕ) : B k = 1 + t / E k := by
    unfold B
    have := P.pos k
    rw [neg_div,sub_neg_eq_add,←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have large (k : ℕ) : 1 ≤ B k := by
    rw [Bval]
    exact le_add_of_nonneg_right (div_nonneg tp (P.pos k).le)
  have bd (k : ℕ) : A k ≤ B k := by
    rw [Bval]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg tp,abs_of_pos (P.pos k)]
  have val : A i = |t - E i| / E i := by
    unfold A
    rw [←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,one_sub_div (P.pos i).ne',abs_div,abs_of_pos (P.pos i),abs_sub_comm]
  have az : A j = A i := by simp [A,e]
  have S : Tendsto (fun s : Finset ℕ => ∏ k ∈ s, A k) atTop (𝓝 ‖g t / g 0‖) := (P.prod t).norm
  have T : Tendsto (fun s : Finset ℕ => ∏ k ∈ s, B k) atTop
      (𝓝 ‖g (-(t:ℂ)) / g 0‖) := (P.prod _).norm
  apply le_of_tendsto_of_tendsto S (T.const_mul _)
  filter_upwards [eventually_ge_atTop ({i,j}:Finset ℕ)] with s hs
  change (∏ k ∈ s, A k) ≤ _ * ∏ k ∈ s, B k
  rw [←Finset.prod_sdiff hs,Finset.prod_pair ne,az,val,←sq,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (Finset.prod_le_prod₀ (fun k _ => show 0 ≤ A k from norm_nonneg _) (fun k _ => bd k)).trans ?_
  exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset
    (fun k _ => zero_le_one.trans (large k)) (fun k _ _ => large k)

end PositiveProduct
end KiwiLean.R406
