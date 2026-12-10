import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-! Wave 10.3: uniform cutoff arithmetic for low and high ranks. -/
namespace KiwiLean.Wave10_3Threshold
open Filter
open scoped Topology

def scale (n : ℕ) : ℕ := n.sqrt.sqrt

theorem scale_fourth_le (n : ℕ) : scale n ^ 4 ≤ n := by
  have H := Nat.pow_le_pow_left (Nat.sqrt_le' n.sqrt) 2
  rw [← pow_mul] at H
  exact H.trans (Nat.sqrt_le' n)

theorem scale_tendsto : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  refine eventually_atTop.mpr ⟨b^4, fun n hn => ?_⟩
  apply Nat.le_sqrt'.mpr
  apply Nat.le_sqrt'.mpr
  simpa only [← pow_mul] using hn

theorem exponent_lt_pow {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : s < p^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    have H := Nat.mul_le_mul_left (p^s) hp
    omega

/-- At sufficiently large ambient size the high-rank case is uniformly
small, and the low-rank mixing error is uniformly small as well. -/
theorem cutoff_eventually_small {p : ℕ} (hp : 2 ≤ p)
    {η ρ ε : ℝ} (η0 : 0 ≤ η) (η1 : η < 1) (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1) (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℕ,
      (scale n ^ 2 < p^s → η^s ≤ ε) ∧
      (p^s ≤ scale n ^ 2 → (s:ℝ)*ρ^(scale n) ≤ ε) := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one η0 η1)).2 ε ε0)
  have he := (tendsto_order.mp ((tendsto_pow_const_mul_const_pow_of_lt_one 2 ρ0 ρ1).comp
      scale_tendsto)).2 ε ε0
  filter_upwards [(tendsto_atTop.mp scale_tendsto) (p^S),he] with n hn h
  intro s
  constructor
  · intro hs
    have H : p^S ≤ scale n ^ 2 := hn.trans (Nat.le_self_pow (by decide) _)
    have HS : S ≤ s := by
      by_contra! h'
      exact (H.trans_lt hs).not_ge (Nat.pow_le_pow_right (by omega) h'.le)
    exact (hS s HS).le
  · intro hs
    have H : (s:ℝ) ≤ (scale n:ℝ)^2 := by
      exact_mod_cast ((exponent_lt_pow hp s).le.trans hs)
    exact (mul_le_mul_of_nonneg_right H (pow_nonneg ρ0 _)).trans h.le

/-- If the rare count is at most `K*m³`, the retained fraction is at least
any fixed ell<1 once m is sufficiently large, using m⁴≤N. -/
theorem retained_fraction_le (n s K : ℕ) {ell : ℝ} (hell : ell ≤ 1) (hs : s ≤ n)
    (hra : n-s ≤ K * scale n ^ 3) (hK : (K:ℝ) ≤ (1-ell)*(scale n:ℝ)) :
    ell*(n:ℝ) ≤ s := by
  have H := mul_le_mul_of_nonneg_right hK (pow_nonneg (Nat.cast_nonneg (scale n)) 3)
  have HB : (1-ell)*(scale n:ℝ)^4 ≤ (1-ell)*(n:ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast scale_fourth_le n) (sub_nonneg.mpr hell)
  have HR : (n:ℝ)-(s:ℝ) ≤ (K:ℝ)*(scale n:ℝ)^3 := by
    rw [← Nat.cast_sub hs]
    exact_mod_cast (show (n-s : ℕ) ≤ _ from hra)
  have HE : (1-ell)*(scale n:ℝ)*(scale n:ℝ)^3 = (1-ell)*(scale n:ℝ)^4 := by ring
  rw [HE] at H
  linarith

theorem normalized_collision_compare {n s b a ell C : ℝ}
    (hn : 0 < n) (hell : 0 < ell) (hS : ell*n ≤ s) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hcoef : b ≤ a*ell^2) :
    b*C/s^2 ≤ a*(C/n^2) := by
  have hs : 0 < s := (mul_pos hell hn).trans_le hS
  have H : ell^2*n^2 ≤ s^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hell.le hn.le) hS _
  apply (div_le_iff₀ (pow_pos hs 2)).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hn 2)).mpr
  calc
    _ ≤ (a*ell^2*C)*n^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hC) (sq_nonneg _)
    _ = (a*C)*(ell^2*n^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (mul_nonneg ha hC)

#print axioms retained_fraction_le
#print axioms normalized_collision_compare
theorem choose_retention {a b : ℝ} (hb : 0 ≤ b) (h : b < a) :
    ∃ ell : ℝ, 0 < ell ∧ ell < 1 ∧ b ≤ a*ell^2 := by
  have ha : 0 < a := hb.trans_lt h
  let δ := (a-b)/(4*a)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (by linarith)
  have hδ1 : δ < 1 := (div_lt_iff₀ (by linarith : 0 < 4*a)).mpr (by linarith)
  refine ⟨1-δ,sub_pos.mpr hδ1,sub_lt_self _ hδ,?_⟩
  have H : δ*(4*a) = a-b := div_mul_cancel₀ _ (by positivity)
  have L := mul_nonneg ha.le (sq_nonneg δ)
  nlinarith

theorem retention_eventually (K : ℕ) {ell : ℝ} (hell : ell < 1) :
    ∀ᶠ n in atTop, 0 < scale n ∧ (K:ℝ) ≤ (1-ell)*(scale n:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((K:ℝ)/(1-ell))
  filter_upwards [(tendsto_atTop.mp scale_tendsto) (max 1 B)] with n hn
  have hB' : B ≤ scale n := (le_max_right _ _).trans hn
  have H := (div_lt_iff₀ (sub_pos.mpr hell)).mp hB
  have H' : (B:ℝ) ≤ scale n := by exact_mod_cast hB'
  exact ⟨(by omega), H.le.trans (by
    rw [mul_comm (1-ell)]
    exact mul_le_mul_of_nonneg_right H' (sub_nonneg.mpr hell.le))⟩

#print axioms choose_retention
#print axioms retention_eventually
#print axioms cutoff_eventually_small
end KiwiLean.Wave10_3Threshold
