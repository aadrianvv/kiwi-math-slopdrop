import KiwiLean.R411.CollarProduct

/-! # Uniform widths for the polynomial initial segment -/
noncomputable section
namespace KiwiLean.R411.Collar
open Real Spline Set

variable {n k : ℕ} {d b L : ℝ}

def distance (n k : ℕ) :=
  if n-k ≤ 49 then NearLarge.cutoff n k else NearMiddle.d n k

def adjustedWidth (n k : ℕ) (d : ℝ) := d / distance n k * width n k

theorem distance_bounds (n k : ℕ) :
    0.25*((k:ℝ)/n)^2 ≤ distance n k ∧ distance n k ≤ 0.31*((k:ℝ)/n)^2 := by
  unfold distance NearLarge.cutoff NearMiddle.d
  split <;> constructor <;> nlinarith [sq_nonneg ((k:ℝ)/n)]

theorem width_bounds (hk : 0 < k) (hkn : k < n) :
    0 < distance n k ∧ distance n k < width n k ∧ width n k ≤ 7/15 := by
  have hn : 0 < n := by omega
  have h : (k:ℝ) < n := by exact_mod_cast hkn
  have hs : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr h.le
  obtain ⟨hl,hu⟩ := distance_bounds n k
  refine ⟨lt_of_lt_of_le (by positivity) hl,hu.trans_lt ?_,?_⟩
  · have hh : ((k:ℝ)/n)^2 ≤ (k:ℝ)/n := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) hs
    refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.31)).trans_lt ?_
    unfold width
    field_simp
    linarith
  · unfold width
    field_simp
    linarith

theorem ratio_lower (hk : 38 ≤ k) (hr : 26 ≤ n-k) :
    1 ≤ ((n-k:ℕ):ℝ) * (distance n k / width n k) := by
  have hn : 0 < n := by omega
  have hw : 0 < width n k := by unfold width; positivity
  have hk' : (38:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : 26 ≤ (n:ℝ)-k := by
    exact (le_sub_iff_add_le.mpr (by exact_mod_cast (show 26+k ≤ n by omega)))
  have ht : 3*(n:ℝ) ≤ ((n:ℝ)-k)*k := by nlinarith
  rw [←mul_div_assoc,le_div_iff₀ hw,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (distance_bounds n k).1 (by positivity))
  rw [Nat.cast_sub (by omega : k ≤ n)]
  unfold width
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ)+k/2 by positivity),
    mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ (k:ℝ) by positivity)]

theorem adjusted_bounds (hk : 0 < k) (hkn : k < n) (hd : d ∈ Ioc 0 (distance n k)) :
    d < adjustedWidth n k d ∧ adjustedWidth n k d ≤ width n k := by
  obtain ⟨hp,hl,_⟩ := width_bounds hk hkn
  unfold adjustedWidth
  constructor
  · rw [div_mul_eq_mul_div,lt_div_iff₀ hp]
    exact mul_lt_mul_of_pos_left hl hd.1
  · exact mul_le_of_le_one_left (hp.trans hl).le ((div_le_one hp).mpr hd.2)

theorem gain (hk : 38 ≤ k) (hr : 26 ≤ n-k) (hd : d ∈ Ioc 0 (distance n k)) :
    Gain n k (adjustedWidth n k d) d := by
  have hn : 0 < n := by omega
  have hp := (width_bounds (n := n) (k := k) (by omega) (by omega)).1
  have hw : 0 < width n k := by unfold width; positivity
  obtain ⟨hl,hu⟩ := adjusted_bounds (by omega) (by omega) hd
  have hb := hd.1.trans hl
  have he : d/adjustedWidth n k d = distance n k/width n k := by
    have := hd.1
    unfold adjustedWidth
    field_simp
  let t := d/adjustedWidth n k d
  have ht : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hb).mpr hl.le)
  have he' : (1-t)^(n-k) ≤ 1/2 := by
    have hc : 1-t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    refine (pow_le_pow_left₀ ht hc _).trans ?_
    rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg,←one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hh := ratio_lower hk hr
    rw [←he] at hh
    exact le_trans (by unfold t; linarith)
      (Real.add_one_le_exp _)
  have hD : 0 < D n k := by unfold D; positivity
  have hlt : (0.952:ℝ)^k < 1/4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt (by norm_num)
  have hh : adjustedWidth n k d ^ k * ((n-k).factorial:ℝ) * D n k / n.factorial < 1/4 := by
    refine lt_of_le_of_lt ?_ ((product_bound hn (by omega : 0 < k)).trans_lt hlt)
    gcongr
  unfold Gain
  unfold t at he'
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),mul_div_assoc (2:ℝ)]
  linarith only [hh,he']

theorem small_of_adjusted (hk : 38 ≤ k) (hr : 26 ≤ n-k) (hL : 2 ≤ L)
    (h : ∀ d ∈ Ioc 0 (distance n k), FrozenDominance n k L (adjustedWidth n k d) d) :
    SmallNeighborhood n k L := by
  apply small_of_frozen (by omega) hL
  intro d hd _ hc
  have hp := Central.scale_pos (show k < n by omega)
  have he : cutoffTime n k = NearLarge.scale n k * distance n k := by
    unfold cutoffTime distance NearMiddle.t₀
    split <;> rfl
  rw [he] at hc
  have hd' : d ∈ Ioc 0 (distance n k) := ⟨hd,(lt_of_mul_lt_mul_left hc hp.le).le⟩
  obtain ⟨hl,hu⟩ := adjusted_bounds (by omega) (by omega) hd'
  have hb := (width_bounds (n := n) (k := k) (by omega) (by omega)).2.2
  exact ⟨_,⟨hd.trans hl,hu.trans (hb.trans (by linarith))⟩,hl.le,gain hk hr hd',h _ hd'⟩

#print axioms small_of_adjusted
end KiwiLean.R411.Collar
