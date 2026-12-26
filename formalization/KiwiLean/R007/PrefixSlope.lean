import KiwiLean.R007.PrefixTransfer

/-! # One high-frequency slope controls all earlier cuts -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset Pressure
open scoped ENNReal Classical Topology

private theorem padded_cap (u : DurfeeCode) (k D : ℕ) (hd : u.d ≤ D) :
    cappedMass k u.counts.1 = ∑ i ∈ range D, min k (i+1) * countX i u := by
  rw [← sum_subset (range_mono hd) (f:=fun i => min k (i+1) * countX i u) (by
    intro i _ hi
    simp [countX,show ¬i < u.d from fun h => hi (mem_range.mpr h)]),
    ← Fin.sum_univ_eq_sum_range,cappedMass]
  exact sum_congr rfl fun i _ => by simp [countX,i.isLt]

theorem low_cap (u : DurfeeCode) {k m : ℕ} (hk : k ≤ m) :
    cappedMass k (lowWings m u).1 + k*cappedMass (m+1) u.counts.1 =
      cappedMass k u.counts.1 + k*cappedMass m u.counts.1 := by
  let D := max m u.d
  have he : cappedMass k (lowWings m u).1 =
      ∑ i ∈ range D, if i < m then min k (i+1) * countX i u else 0 := by
    rw [← sum_filter]
    have h' : (range D).filter (fun i => i < m) = range m := by
      ext i
      simp only [mem_filter,mem_range,D]
      omega
    rw [h',← Fin.sum_univ_eq_sum_range]
    rfl
  rw [he,padded_cap u _ D (le_max_right ..),padded_cap u k D (le_max_right ..),
    padded_cap u m D (le_max_right ..),mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < m
  · rw [ite_eq_left hi,min_eq_right (by omega : i+1 ≤ m+1),min_eq_right (by omega : i+1 ≤ m)]
  rw [ite_eq_right hi,min_eq_left (by omega : m+1 ≤ i+1),min_eq_left (by omega : k ≤ i+1),
    min_eq_left (by omega : m ≤ i+1)]
  ring

def lowGap (M : ℝ) {m : ℕ} (v : ArrayPair m) (k : ℕ) :=
  ((cappedMass k v.2:ℝ) - cappedMass k v.1)/M
def slope {n : ℕ} (u : atArea n) (m : ℕ) := gap u (m+1) - gap u m

theorem gap_split {n : ℕ} (u : atArea n) {k m : ℕ} (hk : k ≤ m) :
    gap u k = lowGap (temperature n) (lowWings m u.val) k + k*slope u m := by
  have h1 := congrArg (Nat.cast (R:=ℝ)) (low_cap u.val hk)
  have h2 := congrArg (Nat.cast (R:=ℝ)) (low_cap (flip u.val) hk)
  change ((cappedMass k (lowWings m u.val).2 + k*cappedMass (m+1) u.val.counts.2 : ℕ):ℝ) =
    ((cappedMass k u.val.counts.2 + k*cappedMass m u.val.counts.2:ℕ):ℝ) at h2
  push_cast at h1 h2
  unfold slope gap lowGap
  field_simp [(temperature_pos n).ne']
  linear_combination h1 - h2

def tailW (m i : ℕ) := (m:ℝ) * (cutW (m+1) i - cutW m i)
theorem tailW_bound (m i : ℕ) : |tailW m i| ≤ cutW m i := by
  unfold tailW cutW
  have hp : 0 < (i:ℝ)+1 := by positivity
  by_cases hi : i < m
  · rw [min_eq_left ((one_le_div hp).mpr (by exact_mod_cast (show i+1 ≤ m+1 by omega))),
      min_eq_left ((one_le_div hp).mpr (by exact_mod_cast hi))]
    simp
  rw [min_eq_right ((div_le_one hp).mpr (by exact_mod_cast (show m+1 ≤ i+1 by omega))),
    min_eq_right ((div_le_one hp).mpr (by exact_mod_cast (show m ≤ i+1 by omega)))]
  push_cast
  rw [← sub_div,add_sub_cancel_left,mul_one_div,abs_of_nonneg (by positivity)]

theorem tailW_sq (m d : ℕ) (hm : 0 < m) :
    (∑ i : Fin d, tailW m i.val ^ 2) ≤ 4*m := by
  have he := outside_sq m m m d hm (by nlinarith)
  have hz (i : ℕ) : windowW m m m i = 0 := by unfold windowW; split <;> first | rfl | omega
  simp only [hz,sub_zero] at he
  apply le_trans _ (he.trans (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]))
  apply sum_le_sum
  intro i _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (tailW_bound _ _) _

theorem slope_mgf {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : |a| ≤ 1/2) :
    (∑ u : atArea n, exp (a*(m:ℝ)*slope u m)) ≤
      C * partCount n * exp (4*momentCost*a^2*m) := by
  have hw (i : ℕ) : |a * tailW m i| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg a) ((tailW_bound m i).trans (min_le_left ..))).trans ha
  have he (u : atArea n) (b : Bits n.sqrt) :
      a*(m:ℝ)*slope (shuffle b u) m = linear u b (fun i => a*tailW m i) := by
    rw [slope,gap_shuffle,gap_shuffle,linear_as_sum,linear_as_sum,linear_as_sum,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold tailW
    ring
  apply (linear_mgf hc h _ _ hw he).trans
  apply mul_le_mul_of_nonneg_left _ (mul_pos hc (partCount_pos n)).le
  rw [exp_le_exp]
  simp only [mul_pow,← mul_sum]
  have hp := momentCost_nonneg
  linear_combination momentCost*a^2 * tailW_sq m n.sqrt hm

#print axioms gap_split
#print axioms slope_mgf
end KiwiLean.R007.Switch.Low
