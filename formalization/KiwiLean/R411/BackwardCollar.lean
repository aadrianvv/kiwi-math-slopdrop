import KiwiLean.R411.KarlinHigh

/-! # A comparison through radius 0.29(k/n)² when k ≥ n/2 -/
noncomputable section
namespace KiwiLean.R411.Backward
open Collar Polynomial Set Spline

variable {n k : ℕ} {d L : ℝ} {F : ℝ → ℝ}

def radius (n k : ℕ) := 0.29*((k:ℝ)/n)^2
def breadth (n k : ℕ) (d : ℝ) := d / radius n k * width n k

theorem bounds (hk : 50 ≤ k) (hr : 4 ≤ n-k) (hd : d ∈ Ioc 0 (radius n k)) :
    d < breadth n k d ∧ breadth n k d ≤ width n k := by
  have hn : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have hs : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr
    (by exact_mod_cast (show k ≤ n by omega))
  have hl : radius n k < width n k := by
    have hh : ((k:ℝ)/n)^2 ≤ (k:ℝ)/n := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) hs
    refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.29)).trans_lt ?_
    unfold width
    field_simp
    linarith [show (0:ℝ) < n by positivity,show (k:ℝ) ≤ n by exact_mod_cast (show k ≤ n by omega)]
  have hp := hd.1.trans_le hd.2
  unfold breadth
  constructor
  · rw [div_mul_eq_mul_div,lt_div_iff₀ hp]
    exact mul_lt_mul_of_pos_left hl hd.1
  exact mul_le_of_le_one_left (hp.trans hl).le ((div_le_one hp).mpr hd.2)

theorem cost (hk : 50 ≤ k) (hr : 4 ≤ n-k)
    :
    (start n k + radius n k / 2) * barrier n (start n k) (width n k) < k := by
  have hn : 0 < n := by omega
  have hk' : (50:ℝ) ≤ k := by exact_mod_cast hk
  have hs := barrier_width (show 0 < k by omega) (show k < n by omega)
  have he : ((k:ℝ)/n)^2 * barrier n (start n k) (width n k) ≤ 12.5 + 4.174*k := by
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k:ℝ))
    rw [mul_add,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),←mul_assoc,
      ←mul_div_assoc,←sq,←div_pow] at hh
    linarith only [hh]
  unfold radius start at *
  linarith only [he,hk']

theorem controls {m : ℕ} {z : ℕ → ℝ} (hk : 50 ≤ k) (hr : 4 ≤ n-k)
    (hd : d ∈ Set.Ioc 0 (radius n k))
    (hc : Capped n (breadth n k d) m z) :
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0| := by
  have hn : 0 < n := by omega
  have hk' : 0 < k := by omega
  have hw : 0 < width n k := by unfold width; positivity
  have hu : 0 < start n k := by unfold start; positivity
  have ht := hd.1.trans_le hd.2
  let a := d / radius n k
  have ha : a ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos hd.1 ht,(div_le_one ht).mpr hd.2⟩
  have hb : 0 ≤ breadth n k d := (mul_pos ha.1 hw).le
  have he := hc.phi_le ha hw hu
  have hp := mul_pos ha.1 hu
  apply derivative_comparison (x := -(a*start n k)) (term_splits _ _)
    (fun i => (neg_neg_of_pos hp).trans_le (hc.nonneg hb i))
    hd.1.le (by linarith [hd.1]) hk'
  have hh : d/2 - -(a*start n k) = (start n k + radius n k/2)*a := by
    dsimp [a]
    field_simp
    ring
  rw [hh,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt (cost hk hr)

theorem ratio_lower (hk : 50 ≤ k) (hr : 4 ≤ n-k) :
    1 ≤ ((n-k:ℕ):ℝ) * (radius n k / width n k) := by
  have hn : 0 < n := by omega
  have hw : 0 < width n k := by unfold width; positivity
  have hk' : (50:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : 4 ≤ (n:ℝ)-k := by
    exact (le_sub_iff_add_le.mpr (by exact_mod_cast (show 4+k ≤ n by omega)))
  have ht : 3*(n:ℝ) ≤ ((n:ℝ)-k)*k := by nlinarith
  rw [←mul_div_assoc,le_div_iff₀ hw,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (by unfold radius; nlinarith [sq_nonneg ((k:ℝ)/n)] : 0.25*((k:ℝ)/n)^2 ≤ radius n k) (by positivity))
  rw [Nat.cast_sub (by omega : k ≤ n)]
  unfold width
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ)+k/2 by positivity),
    mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ (k:ℝ) by positivity)]

theorem gain (hk : 50 ≤ k) (hr : 4 ≤ n-k) (hd : d ∈ Ioc 0 (radius n k)) :
    Gain n k (breadth n k d) d := by
  have hn : 0 < n := by omega
  have hp := hd.1.trans_le hd.2
  have hw : 0 < width n k := by unfold width; positivity
  obtain ⟨hl,hu⟩ := bounds hk hr hd
  have hb := hd.1.trans hl
  have he : d/breadth n k d = radius n k/width n k := by
    have := hd.1
    unfold breadth
    field_simp
  let t := d/breadth n k d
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
  have hh : breadth n k d ^ k * ((n-k).factorial:ℝ) * D n k / n.factorial < 1/4 := by
    refine lt_of_le_of_lt ?_ ((product_bound hn (by omega : 0 < k)).trans_lt hlt)
    gcongr
  unfold Gain
  unfold t at he'
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),mul_div_assoc (2:ℝ)]
  linarith only [hh,he']

theorem close (hn : 100 ≤ n) (hk : 50 ≤ k) (hr : 4 ≤ n-k) (hL : 2 ≤ L)
    (hf : IntervalAdmissible n 0 L F) (hd : d ∈ Ioc 0 (radius n k)) :
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧ |iteratedDeriv k F d| < |iteratedDeriv k G 0| := by
  obtain ⟨hl,hu⟩ := bounds hk hr hd
  have hb : breadth n k d ∈ Ioc (0:ℝ) (7/15) :=
    ⟨hd.1.trans hl,hu.trans (width_bounds (by omega) (by omega)).2.2⟩
  have hh := (alternant_exists hn hL hb).pairs (by omega) hL hb
  have ht : ControlsTerms n k (breadth n k d) d := fun hc => controls hk hr hd hc
  have he := hh.dominance_of_terms (by omega) ⟨hd.1,hl.le⟩ ht
  exact Collar.compare (by omega) hL ⟨hb.1,by linarith [hb.2]⟩ ⟨hd.1.le,hl.le⟩
    (gain hk hr hd) he hf

#print axioms close
end KiwiLean.R411.Backward
