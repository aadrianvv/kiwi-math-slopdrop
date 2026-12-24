import KiwiLean.R411.KarlinHigh

/-! # The initial interval from k = 26 through k = n−50 -/
namespace KiwiLean.R411.Quarter
open Collar Set Spline Polynomial

variable {n k : ℕ} {d L : ℝ} {F : ℝ → ℝ}
theorem barrier_lt26 (hk : 26 ≤ k) (hr : 50 ≤ n-k)
    :
    (start n k + distance n k / 2) * barrier n (start n k) (width n k) < k := by
  have hn : 0 < n := by omega
  have hk' : (26:ℝ) ≤ k := by exact_mod_cast hk
  have hs := barrier_width (show 0 < k by omega) (show k < n by omega)
  have he : ((k:ℝ)/n)^2 * barrier n (start n k) (width n k) ≤ 12.5 + 4.174*k := by
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k:ℝ))
    rw [mul_add,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),←mul_assoc,
      ←mul_div_assoc,←sq,←div_pow] at hh
    linarith only [hh]
  rw [distance,ite_eq_right (by omega : ¬ n-k ≤ 49)]
  unfold NearMiddle.d start at *
  linarith only [he,hk']

theorem term_bound26 {m : ℕ} {z : ℕ → ℝ} (hk : 26 ≤ k) (hr : 50 ≤ n-k)
    (hd : d ∈ Set.Ioc 0 (distance n k))
    (hc : Capped n (adjustedWidth n k d) m z) :
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0| := by
  have hn : 0 < n := by omega
  have hk' : 0 < k := by omega
  have hw : 0 < width n k := by unfold width; positivity
  have hu : 0 < start n k := by unfold start; positivity
  have ht := hd.1.trans_le hd.2
  let a := d / distance n k
  have ha : a ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos hd.1 ht,(div_le_one ht).mpr hd.2⟩
  have hb : 0 ≤ adjustedWidth n k d := (mul_pos ha.1 hw).le
  have he := hc.phi_le ha hw hu
  have hp := mul_pos ha.1 hu
  apply derivative_comparison (x := -(a*start n k)) (term_splits _ _)
    (fun i => (neg_neg_of_pos hp).trans_le (hc.nonneg hb i))
    hd.1.le (by linarith [hd.1]) hk'
  have hh : d/2 - -(a*start n k) = (start n k + distance n k/2)*a := by
    dsimp [a]
    field_simp
    ring
  rw [hh,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt (barrier_lt26 hk hr)

theorem ratio_lower26 (hk : 26 ≤ k) (hr : 50 ≤ n-k) :
    2 ≤ ((n-k:ℕ):ℝ) * (distance n k / width n k) := by
  have hn : 0 < n := by omega
  have hw : 0 < width n k := by unfold width; positivity
  have hk' : (26:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : 50 ≤ (n:ℝ)-k := by
    exact (le_sub_iff_add_le.mpr (by exact_mod_cast (show 50+k ≤ n by omega)))
  have ht : 6*(n:ℝ) ≤ ((n:ℝ)-k)*k := by nlinarith
  rw [←mul_div_assoc,le_div_iff₀ hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (distance_bounds n k).1 (by positivity))
  rw [Nat.cast_sub (by omega : k ≤ n)]
  unfold width
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ)+k/2 by positivity),
    mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ (k:ℝ) by positivity)]

theorem gain26 (hk : 26 ≤ k) (hr : 50 ≤ n-k) (hd : d ∈ Ioc 0 (distance n k)) :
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
  have he' : (1-t)^(n-k) ≤ 1/3 := by
    have hc : 1-t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    refine (pow_le_pow_left₀ ht hc _).trans ?_
    rw [←Real.exp_nat_mul,mul_neg,Real.exp_neg,←one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hh := ratio_lower26 hk hr
    rw [←he] at hh
    exact le_trans (by unfold t; linarith)
      (Real.add_one_le_exp _)
  have hD : 0 < D n k := by unfold D; positivity
  have hlt : (0.952:ℝ)^k < 1/3 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt (by norm_num)
  have hh : adjustedWidth n k d ^ k * ((n-k).factorial:ℝ) * D n k / n.factorial < 1/3 := by
    refine lt_of_le_of_lt ?_ ((product_bound hn (by omega : 0 < k)).trans_lt hlt)
    gcongr
  unfold Gain
  unfold t at he'
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),mul_div_assoc (2:ℝ)]
  linarith only [hh,he']

theorem close26 (hn : 100 ≤ n) (hk : 26 ≤ k) (hr : 50 ≤ n-k) (hL : 2 ≤ L)
    (hf : IntervalAdmissible n 0 L F) (hd : d ∈ Ioc 0 (NearMiddle.d n k)) :
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧ |iteratedDeriv k F d| < |iteratedDeriv k G 0| := by
  have hd' : d ∈ Ioc 0 (distance n k) := by
    rwa [distance,ite_eq_right (by omega : ¬ n-k ≤ 49)]
  obtain ⟨hl,hu⟩ := adjusted_bounds (by omega) (by omega) hd'
  have hb : adjustedWidth n k d ∈ Ioc (0:ℝ) (7/15) :=
    ⟨hd.1.trans hl,hu.trans (width_bounds (by omega) (by omega)).2.2⟩
  have hh := (alternant_exists hn hL hb).pairs (by omega) hL hb
  have ht : ControlsTerms n k (adjustedWidth n k d) d := fun hc => term_bound26 hk hr hd' hc
  have he := hh.dominance_of_terms (by omega) ⟨hd.1,hl.le⟩ ht
  exact Collar.compare (by omega) hL ⟨hb.1,by linarith [hb.2]⟩ ⟨hd.1.le,hl.le⟩
    (gain26 hk hr hd') he hf

theorem barrier_lt (hk : 31 ≤ k) (hr : 50 ≤ n-k)
    :
    (start n k + distance n k / 2) * barrier n (start n k) (width n k) < k :=
  barrier_lt26 (by omega) hr

theorem term_bound {m : ℕ} {z : ℕ → ℝ} (hk : 31 ≤ k) (hr : 50 ≤ n-k)
    (hd : d ∈ Set.Ioc 0 (distance n k))
    (hc : Capped n (adjustedWidth n k d) m z) :
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0| :=
  term_bound26 (by omega) hr hd hc

theorem ratio_lower (hk : 31 ≤ k) (hr : 50 ≤ n-k) :
    1 ≤ ((n-k:ℕ):ℝ) * (distance n k / width n k) :=
  le_trans (by norm_num : (1:ℝ) ≤ 2) (ratio_lower26 (by omega) hr)

theorem gain (hk : 31 ≤ k) (hr : 50 ≤ n-k) (hd : d ∈ Ioc 0 (distance n k)) :
    Gain n k (adjustedWidth n k d) d :=
  gain26 (by omega) hr hd

theorem close (hn : 100 ≤ n) (hk : 31 ≤ k) (hr : 50 ≤ n-k) (hL : 2 ≤ L)
    (hf : IntervalAdmissible n 0 L F) (hd : d ∈ Ioc 0 (NearMiddle.d n k)) :
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧ |iteratedDeriv k F d| < |iteratedDeriv k G 0| :=
  close26 hn (by omega) hr hL hf hd

#print axioms close
end KiwiLean.R411.Quarter
