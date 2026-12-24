module

public import KiwiLean.P6a.Realizes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two extremal counts and the passage to exponential rates. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Filter Real Topology
noncomputable section

/-- Maximum number of extensions at or above the prescribed density. -/
def fPlus (n : ℕ) (δ : ℝ) : ℕ :=
  sSup {e | ∃ c, Realizes n c e ∧ δ * (n.choose 2 : ℝ) ≤ c}

/-- Minimum number of extensions at or below the prescribed density. -/
def fMinus (n : ℕ) (δ : ℝ) : ℕ :=
  sInf {e | ∃ c, Realizes n c e ∧ (c:ℝ) ≤ δ * (n.choose 2 : ℝ)}

theorem bounded_extensions (n : ℕ) (δ : ℝ) :
    BddAbove {e | ∃ c, Realizes n c e ∧ δ * (n.choose 2 : ℝ) ≤ c} := by
  classical
  refine ⟨(n-1+1)^n,?_⟩
  rintro _ ⟨_,⟨V,_,_,_,rfl,rfl,rfl⟩,_⟩
  unfold extensions orders
  apply (card_filter_le ..).trans
  apply (card_filter_le ..).trans
  simp [Fintype.card_piFinset]

theorem root_limit {g : ℕ → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      exp ((n:ℝ)*(a-ε)) ≤ g n ∧ g n ≤ exp ((n:ℝ)*(a+ε))) :
    Tendsto (fun n : ℕ => g n ^ (1 / (n:ℝ))) atTop (𝓝 (exp a)) := by
  have hr (n : ℕ) (hn : 0 < n) (x : ℝ) : exp ((n:ℝ)*x) ^ (1 / (n:ℝ)) = exp x := by
    rw [← exp_mul]
    congr 1
    field_simp
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨r,hr₁,hr₂⟩ := exists_between (max_lt (exp_pos a) hl)
    obtain ⟨hr₀,hlr⟩ := max_lt_iff.mp hr₁
    have hlog := (log_lt_iff_lt_exp hr₀).mpr hr₂
    filter_upwards [h (a-log r) (sub_pos.mpr hlog),eventually_gt_atTop 0] with n hh hn
    have hx := rpow_le_rpow (exp_pos _).le hh.1 (by positivity : 0 ≤ 1/(n:ℝ))
    rw [hr n hn,sub_sub_cancel,exp_log hr₀] at hx
    exact hlr.trans_le hx
  · intro u hu
    have hlog := (lt_log_iff_exp_lt ((exp_pos a).trans hu)).mpr hu
    obtain ⟨r,hr₁,hr₂⟩ := exists_between hlog
    filter_upwards [h (r-a) (sub_pos.mpr hr₁),eventually_gt_atTop 0] with n hh hn
    have hx := rpow_le_rpow ((exp_pos _).le.trans hh.1) hh.2 (by positivity : 0 ≤ 1/(n:ℝ))
    rw [hr n hn,add_sub_cancel] at hx
    exact hx.trans_lt ((lt_log_iff_exp_lt ((exp_pos a).trans hu)).mp hr₂)

end
end KiwiLean.P6a
