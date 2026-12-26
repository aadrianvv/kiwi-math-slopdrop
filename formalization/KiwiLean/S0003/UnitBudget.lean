import KiwiLean.S0003.GreenGroups

/-! A uniform upper bound, valid also for starts near the target.
Only the trivial one-unit hitting bound is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {x t δ : ι → ℝ} {g : ℝ}

lemma unit_budget (V C : ℝ) (hg : 0 < g) (ht : Tendsto t l atTop)
    (hx : Tendsto x l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0)) :
    ∀ᶠ i in l, relativeBudget V g C (x i) (t i) 1 (δ i) ≤ 2 := by
  have B := (relative_budget_limit hg ht hx (tendsto_const_nhds (x := (0:ℝ))) hδ V C).add
    hδ.rexp
  rw [exp_zero,zero_add] at B
  filter_upwards [B.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with i hi
  apply le_trans _ hi.le
  unfold relativeBudget budget
  exact le_of_eq (by ring)

lemma gain_upper {k : ℕ} {p base price b y : ℝ}
    (ratio : |p / exp (-price) - 1| ≤ 2) (gain : k * base + b*y ≤ price) :
    p ≤ (exp (-base))^k * (3 * exp (-b*y)) := by
  have H := (div_le_iff₀ (exp_pos (-price))).mp
    (show p / exp (-price) ≤ 3 by linarith [(abs_le.mp ratio).2])
  refine H.trans ?_
  rw [← exp_nat_mul,show exp ((k:ℝ) * -base) * (3 * exp (-b*y)) =
    3 * (exp ((k:ℝ) * -base) * exp (-b*y)) by ring,←exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
  linarith

end KiwiLean.S0003.Green
