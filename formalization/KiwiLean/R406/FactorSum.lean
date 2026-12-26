import KiwiLean.R406.FactorBound
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Reciprocal summability from a uniform logarithmic remainder at a single negative argument. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

/-- Minimal exponential type with the value at zero fixed as normalization. -/
def MinimalType (g : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ z, ‖g z‖ ≤ ‖g 0‖ * Real.exp (M + ε * ‖z‖)

namespace PositiveRoots
variable (G : PositiveRoots)

theorem tail_remainder (h : MinimalType G.f) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∀ z : ℂ, 2 * ‖z‖ ≤ G.roots n →
    ∃ w : ℂ, (G.tail n).f z = G.f 0 * exp w ∧
      ‖w‖ ≤ (4 * M / G.roots n + 8 * ε) * ‖z‖ := by
  obtain ⟨M,mp,b⟩ := h ε he
  refine ⟨M,mp,fun n z hz => ?_⟩
  have p := G.roots_pos n
  have a : ‖z‖ < G.roots n := by linarith
  obtain ⟨L,hL⟩ := G.tail_log n (show 0 < M + ε * (2 * G.roots n) by positivity)
    (fun z hz => hz ▸ b z)
  refine ⟨L z,(hL z a).1,(hL z a).2.trans ?_⟩
  calc
    _ ≤ 2 * (M + ε * (2 * G.roots n)) * ‖z‖ / (G.roots n / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by field_simp; ring

theorem product_neg (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖G.f (-r)‖ = (∏ i ∈ Finset.range n, (1 + r * (G.roots i)⁻¹)) * ‖(G.tail n).f (-r)‖ := by
  rw [G.tail_product n, norm_mul,norm_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have p := G.roots_pos i
  rw [neg_div,sub_neg_eq_add,←ofReal_div,←ofReal_one,←ofReal_add,norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_mul_inv]

theorem sum_le_product (n : ℕ) {r : ℝ} (hr : 0 < r) :
    1 + r * ∑ i ∈ Finset.range n, (G.roots i)⁻¹ ≤
      ∏ i ∈ Finset.range n, (1 + r * (G.roots i)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have p := G.roots_pos n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    have s := Finset.sum_nonneg (s := Finset.range n) fun i _ => (inv_pos.mpr (G.roots_pos i)).le
    rw [mul_add,←add_assoc, mul_one_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by nlinarith))

theorem reciprocal_sum (h : MinimalType G.f) : Summable (fun n => (G.roots n)⁻¹) := by
  obtain ⟨M,mp,B⟩ := G.tail_remainder h zero_lt_one
  let r := G.roots 0 / 2
  have p := G.roots_pos 0
  have rp : 0 < r := half_pos p
  let C := (4 * M / G.roots 0 + 8 * 1) * r
  let L := ‖G.f 0‖ * Real.exp (-C)
  have lp : 0 < L := mul_pos (norm_pos_iff.mpr G.origin) (Real.exp_pos _)
  apply summable_of_sum_range_le (c := (‖G.f (-r)‖ / L) / r)
    (fun n => (inv_pos.mpr (G.roots_pos n)).le)
  intro n
  have b := G.roots_mono (Nat.zero_le n)
  have eq : ‖(-(r:ℂ))‖ = r := by rw [norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨w,ew,hw⟩ := B n (-r) (by rw [eq]; unfold r; linarith)
  rw [eq] at hw
  have hwc : ‖w‖ ≤ C := hw.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (div_le_div_of_nonneg_left (by positivity) p b) _) rp.le)
  have low : L ≤ ‖(G.tail n).f (-r)‖ := by
    rw [ew,norm_mul,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [neg_le_abs w.re,Complex.abs_re_le_norm w])) (norm_nonneg _)
  rw [le_div_iff₀ rp,mul_comm,le_div_iff₀ lp,G.product_neg n rp]
  have s := Finset.sum_nonneg (s := Finset.range n) fun i _ => (inv_pos.mpr (G.roots_pos i)).le
  exact mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans (G.sum_le_product n rp)) low
    lp.le (Finset.prod_nonneg (fun i _ =>
      add_nonneg zero_le_one (mul_nonneg rp.le (inv_pos.mpr (G.roots_pos i)).le)))

end PositiveRoots
end KiwiLean.R406
