module

public import KiwiLean.P6a.GridUpper
public import KiwiLean.P6a.Mahler
public import KiwiLean.P6a.Stanley
public import KiwiLean.P6a.OrderCount
public import KiwiLean.P6a.Density
public import Mathlib.Data.Nat.Choose.Cast

/-! Universal exponential estimates for the numbers of linear extensions. -/
@[expose] public section
namespace KiwiLean.P6a
open Filter Topology Real

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A fixed shift of the mesh in the lower bound disappears in the limit. -/
theorem GridLower.le_upper {G : SimpleGraph V} {a b : ℝ} (ha : GridLower G a)
    (hb : GridUpper G b) : a ≤ b := by
  obtain ⟨L, hL⟩ := ha
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (L:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have ht := (h.pow (Fintype.card V)).const_mul (b + ε)
  rw [add_zero, one_pow, mul_one] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0, (tendsto_add_atTop_nat L).eventually (hb ε hε)]
    with k hk hU
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkL : (0:ℝ) < (↑(k+L:ℕ) : ℝ) := by positivity
  have h₀ := (hL k).trans ((div_le_iff₀ (pow_pos hkL _)).mp hU)
  rw [Nat.cast_add] at h₀
  rw [← show ((k:ℝ)+L)/k = 1+(L:ℝ)/k by rw [add_div, div_self hk'.ne'],
    div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h₀

variable [PartialOrder V]

private theorem extensions_upper {b : ℝ} (hb : GridUpper (compGraph V) b) :
    (extensions V : ℝ) / (Fintype.card V).factorial ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (orders_limit V) ?_
  simpa only [grid_orders] using hb ε hε

private theorem extensions_lower {b : ℝ} (hb : GridUpper (compGraph V)ᶜ b) :
    1 ≤ (extensions V : ℝ) * b := by
  obtain ⟨a, c, _, hc, ha, hcl, hp⟩ := grid_mahler (compGraph V)
  have hu : GridUpper (compGraph V) ((extensions V : ℝ) / (Fintype.card V).factorial) := by
    intro ε hε
    simp only [grid_orders]
    exact (orders_limit V).eventually_le_const (lt_add_of_pos_right _ hε)
  have ht := (le_div_iff₀ (by positivity)).mp (ha.le_upper hu)
  rw [mul_comm] at ht
  exact hp.trans (mul_le_mul ht (hcl.le_upper hb) hc (by positivity))

/-- For sufficiently large posets, a lower bound on comparable pairs gives
an upper bound on the fraction of permutations that are extensions. An upper
bound on comparable pairs gives a lower bound on the extension count. -/
theorem universal {h : ℝ → ℝ} (H : Scalar.Profile h) {δ ε : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c e, Realizes n c e →
      ((δ * (n.choose 2 : ℝ) ≤ c →
        (e:ℝ) / n.factorial ≤ exp ((n:ℝ)*(-h (1-δ)+ε))) ∧
       ((c:ℝ) ≤ δ * (n.choose 2 : ℝ) → exp ((n:ℝ)*(h δ-ε)) ≤ (e:ℝ))) := by
  classical
  obtain ⟨u, hu, m, hm⟩ := grid_upper H (sub_pos.mpr hd') (sub_lt_self _ hd) he
  obtain ⟨v, hv, l, hl⟩ := grid_upper H hd hd' he
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop m, eventually_ge_atTop l,
    ht.eventually_le_const hu, ht.eventually_le_const hv] with n hn hm' hl' hu' hv'
  intro c e hr
  obtain ⟨V, _, _, _, rfl, rfl, rfl⟩ := hr
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  have hn' : 0 < (Fintype.card V:ℝ) := by positivity
  constructor
  · intro hc
    apply extensions_upper
    apply hm V _ hm'
    rw [comp_density]
    apply le_trans _ (add_le_add_right hu' (1 - δ))
    rw [Nat.cast_choose_two] at hc
    field_simp
    linarith only [hc, mul_le_mul_of_nonneg_right hd'.le hn'.le]
  · intro hc
    rw [show (Fintype.card V:ℝ)*(h δ-ε) = -((Fintype.card V:ℝ)*(-h δ+ε)) by ring,
      exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply extensions_lower
    apply hl V _ hl'
    rw [compl_density, add_comm]
    apply add_le_add _ hv'
    rw [Nat.cast_choose_two] at hc
    rw [div_le_iff₀ (by positivity)]
    linarith only [hc, mul_pos hd hn']

end KiwiLean.P6a
