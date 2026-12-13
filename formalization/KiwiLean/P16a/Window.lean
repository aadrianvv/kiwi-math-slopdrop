module

public import KiwiLean.P16a.Middle

/-! A logarithmic mesh small enough to localize all bounded-length profiles. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real

structure Window (n : ℕ) (d : ℝ) : Prop where
  base : 2 ≤ n
  pos : 0 < d
  small : d ≤ 1/1000000
  large : Thin.Large 16 d n
  bins : ((⌈1/d⌉₊:ℝ)+2)^18 ≤ (n:ℝ)^d

theorem eventually_window :
    ∀ᶠ n : ℕ in atTop, Window n (40 * (log (log n) / log n)) := by
  have hn := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn).const_mul 40
  rw [mul_zero] at hd
  filter_upwards [eventually_ge_atTop 2, hn.eventually_ge_atTop 10000,
    (tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000000))] with n hn' hl hj he
  let L := log n
  let d := 40 * (log L/L)
  change 10000 ≤ L at hl
  change 1 ≤ log L at hj
  have hl' : 0 < L := by linarith
  have hj' : 0 < log L := by linarith
  have hd' : 0 < d := by unfold d; positivity
  have hn₀ : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have heq : (n:ℝ)^d = L^40 := by
    rw [rpow_def_of_pos (by linarith : 0 < (n:ℝ)),show log n*d = (↑(40:ℕ):ℝ)*log L by
      change L*(40*(log L/L)) = _
      push_cast
      field_simp,exp_nat_mul,exp_log hl']
  have hl₂ : L^2 ≤ L^40 := pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨hn',hd',le_of_lt he,⟨hn₀,?_,?_⟩,?_⟩ <;> rw [heq]
  · norm_num; nlinarith
  · change 384*((16:ℝ)+1)*L ≤ _
    nlinarith
  have hb : 1/d ≤ L := by
    rw [div_le_iff₀ hd']
    unfold d
    field_simp
    linarith
  have hc : (⌈1/d⌉₊:ℝ) + 2 ≤ L^2 := by
    nlinarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/d)]
  apply (pow_le_pow_left₀ (by positivity) hc 18).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by decide)

namespace Window
variable {n : ℕ} {d x y : ℝ} (h : Window n d)
include h

lemma one : 1 ≤ (n:ℝ) := h.large.one

lemma npos : 0 < (n:ℝ) := h.large.pos

lemma sep (hx : 0 ≤ x) (hxy : x+d ≤ y) :
    8 * (n:ℝ)^x < (⌊(n:ℝ)^y⌋₊:ℝ) := by
  have hu := mul_le_mul_of_nonneg_left h.large.sixteen (rpow_nonneg (Nat.cast_nonneg n) x)
  rw [← rpow_add h.npos] at hu
  have hv := hu.trans (rpow_le_rpow_of_exponent_le h.one hxy)
  linarith only [hv,one_le_rpow h.one hx,Nat.lt_floor_add_one ((n:ℝ)^y)]

lemma sep_nat (hx : 0 ≤ x) (hxy : x+d ≤ y) :
    8 * ⌊(n:ℝ)^x⌋₊ < ⌊(n:ℝ)^y⌋₊ := by
  exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg n) x))
    (by norm_num : (0:ℝ) ≤ 8)).trans_lt (h.sep hx hxy)

lemma profile_size {J : ℕ} (hj : J ≤ 16) (u v : ℕ) (θ : ℝ)
    (hu : (n:ℝ)^θ ≤ u) (hv : u ≤ (⌈1/d⌉₊+2)^(J+2)*v) : (n:ℝ)^(θ-d) ≤ v := by
  have hc : (((⌈1/d⌉₊+2)^(J+2):ℕ):ℝ) ≤ (n:ℝ)^d := by
    push_cast
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) ⌈1/d⌉₊])
      (show J+2 ≤ 18 by omega)).trans h.bins
  refine (mul_le_mul_iff_right₀ (rpow_pos_of_pos h.npos d)).mp ?_
  rw [← rpow_add h.npos,add_sub_cancel]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
  exact_mod_cast hv

lemma big {J : ℕ} (hj : J ≤ 16) : Thin.Large J d n := by
  have hJ : (J:ℝ) ≤ 16 := by exact_mod_cast hj
  refine ⟨h.large.base,le_trans ?_ h.large.power,le_trans ?_ h.large.log⟩
  · push_cast; linarith
  · apply mul_le_mul_of_nonneg_right _ (log_nonneg h.one)
    push_cast; linarith

end Window
end KiwiLean.P16a
