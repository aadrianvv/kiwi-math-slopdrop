import KiwiLean.S0009.GridBrownian
import KiwiLean.S0009.GridBlocks

/-! Reconstruction of sampled positions by summing the grid increments. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Grid


variable {K : ℕ}

def rebuild (x : Fin K → ℝ) (i : Fin K) : ℝ :=
  (∑ j ∈ Finset.range i.val, if h : j < K then x ⟨j,h⟩ else 0) / √(K:ℝ)

lemma continuous_rebuild : Continuous (rebuild (K := K)) := by
  apply continuous_pi
  intro i
  apply Continuous.div_const
  apply continuous_finsetSum
  intro j hj
  simp only [dite_eq_left ((Finset.mem_range.mp hj).trans i.isLt)]
  exact continuous_apply _

lemma rebuild_diff (x : Fin K → ℝ) (f : ℕ → ℝ)
    (h : ∀ i : Fin K, x i = f (i.val+1) - f i.val) (i : Fin K) :
    rebuild x i = (f i.val - f 0) / √(K:ℝ) := by
  unfold rebuild
  congr 1
  refine Eq.trans ?_ (Finset.sum_range_sub f i.val)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_range.mp hj).trans i.isLt
  rw [dite_eq_left hj']
  exact h ⟨j,hj'⟩

lemma rebuild_brownian {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (kp : 0 < K)
    {ω : Ω} (zero : X 0 ω = 0) :
    rebuild (fun i : Fin K => increment X i ω) = (fun i => X (i.val / (K:ℝ≥0)) ω) := by
  funext i
  rw [rebuild_diff (fun i : Fin K => increment X i ω) (fun j => √(K:ℝ) * X (gridTime K j) ω)
    (fun _ => mul_sub _ _ _) i]
  have z : gridTime K 0 = 0 := by simp [gridTime]
  rw [z, zero, mul_zero, sub_zero, mul_div_cancel_left₀ _ (by positivity)]
  rfl

lemma block_diff (m : ℕ) (i : Fin K) (w : Path) :
    block m i w = (√(m:ℝ))⁻¹ * position w ((i.val+1)*m) -
      (√(m:ℝ))⁻¹ * position w (i.val*m) := by
  unfold position
  rw [Nat.succ_mul, Finset.sum_range_add, Int.cast_add, mul_add, add_sub_cancel_left]
  simp only [block, Function.comp_apply, normalize, raw, coin, Int.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => (w (i.val*m+j) : ℝ))]

lemma rebuild_walk (m : ℕ) (w : Path) :
    rebuild (fun i : Fin K => block m i w) = (fun i =>
      (position w (i.val*m) : ℝ) / √(↑(K*m:ℕ):ℝ)) := by
  funext i
  rw [rebuild_diff _ (fun j => (√(m:ℝ))⁻¹ * position w (j*m))
    (fun j => block_diff m j w) i]
  have z : position w 0 = 0 := by simp [position]
  rw [zero_mul, z, Int.cast_zero,mul_zero,sub_zero,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Grid

end KiwiLean.S0009
