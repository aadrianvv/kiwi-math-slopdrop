import KiwiLean.P4b.FBMContinuous

/-! A deterministic dyadic guard implies a Hölder estimate on [0,1]. -/
namespace KiwiLean.P4a.Moving
open Filter Set Real
open KiwiLean.P4b.Dyadic
noncomputable section

variable {b c H d x y : ℝ} {f : ℝ → ℝ}

def gauge (b : ℝ) := (2/(1-b) + 1)/b

lemma gauge_lower (hb : 0 < b) (hb' : b < 1) : 1 ≤ gauge b := by
  rw [gauge,le_div_iff₀ hb,one_mul]
  have hs : 0 < 1 - b := sub_pos.mpr hb'
  linarith [show 0 < 2/(1-b) by positivity]

private lemma pick_scale (hd : 0 < d) (hd' : d < 1) :
    ∃ n : ℕ, d < ((2:ℝ)^n)⁻¹ ∧ ((2:ℝ)⁻¹)^(n+1) ≤ d := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hd (show (2:ℝ)⁻¹ < 1 by norm_num)
  have he : ∃ n : ℕ, ((2:ℝ)⁻¹)^n ≤ d := ⟨k,hk.le⟩
  have hn : 0 < Nat.find he := by
    have hu := Nat.find_spec he
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hu
    exact hd'.not_ge hu
  refine ⟨Nat.find he-1,?_,?_⟩
  · rw [← inv_pow]
    exact lt_of_not_ge (Nat.find_min he (by omega))
  rw [Nat.sub_add_cancel hn]
  exact Nat.find_spec he

lemma gauge_scale (hh : 0 < H) (hb : 0 < b) (he : b^2 = (2:ℝ)^(-H))
    {n : ℕ} (hn : ((2:ℝ)⁻¹)^(n+1) ≤ d) :
    b^n * b ≤ d^(H/2) := by
  have h : b = (2:ℝ)⁻¹^(H/2) := by
    apply (sq_eq_sq₀ hb.le (by positivity)).mp
    rw [he,← Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ)⁻¹),
      Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),
      show H/2*((2:ℕ):ℝ) = H by push_cast; ring]
  have hr := Real.rpow_le_rpow (by positivity) hn (by positivity : 0 ≤ H/2)
  rw [← Real.rpow_natCast_mul (by positivity),mul_comm ((↑(n+1:ℕ)):ℝ),
    Real.rpow_mul_natCast (by positivity),← h,pow_succ] at hr
  exact hr

private lemma guard_error (hf : Continuous f) (hg : Guard 1 b c f)
    (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hx : |x| ≤ (1:ℕ)) (n : ℕ) :
    dist (f (grid n x)) (f x) ≤ c*b^n/(1-b) := by
  have he := tendsto_nhds_unique (hg.limit hb hb' hc hx)
    ((hf.tendsto x).comp (grid_limit x))
  exact he ▸ hg.error hb hb' hc hx n

private lemma holder_small (hf : Continuous f) (hg : Guard 1 b c f)
    (hh : 0 < H) (hb : 0 < b) (hb' : b < 1) (he : b^2 = (2:ℝ)^(-H))
    (hc : 0 ≤ c) (hx : |x| ≤ (1:ℕ)) (hy : |y| ≤ (1:ℕ))
    (hd : |x-y| < 1) : |f x-f y| ≤ gauge b * c * |x-y|^(H/2) := by
  have hhg := gauge_lower hb hb'
  have hg' := zero_lt_one.trans_le hhg
  by_cases hu : x = y
  · rw [hu,sub_self,abs_zero]
    positivity
  obtain ⟨n,hn,hs⟩ := pick_scale (abs_pos.mpr (sub_ne_zero.mpr hu)) hd
  rw [← Real.dist_eq] at hn
  calc
    _ = dist (f x) (f y) := (Real.dist_eq ..).symm
    _ ≤ dist (f x) (f (grid n x)) + dist (f (grid n x)) (f (grid n y)) +
        dist (f (grid n y)) (f y) := dist_triangle4 _ _ _ _
    _ ≤ c*b^n/(1-b) + c*b^n + c*b^n/(1-b) :=
      add_le_add (add_le_add ((dist_comm ..).trans_le (guard_error hf hg hb.le hb' hc hx n))
        (hg.near hb.le hc hx hy hn)) (guard_error hf hg hb.le hb' hc hy n)
    _ = gauge b * c * (b^n*b) := by
      unfold gauge
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gauge_scale hh hb he hs) (by positivity)

theorem holder (hf : Continuous f) (hg : Guard 1 b c f)
    (hh : 0 < H) (hb : 0 < b) (hb' : b < 1) (he : b^2 = (2:ℝ)^(-H))
    (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |f x-f y| ≤ gauge b * c * |x-y|^(H/2) := by
  by_cases hd : |x-y| < 1
  · exact holder_small hf hg hh hb hb' he hc
      (by simpa only [abs_of_nonneg hx.1,Nat.cast_one] using hx.2)
      (by simpa only [abs_of_nonneg hy.1,Nat.cast_one] using hy.2) hd
  have ht := hg 0 0 (by norm_num [zone,Finset.mem_Icc])
  norm_num [point] at ht
  have hu : |f 1 - f 0| ≤ gauge b*c :=
    ht.trans (le_mul_of_one_le_left hc (gauge_lower hb hb'))
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hd
    have hx' : x = 0 := by linarith [hx.1,hy.2]
    have hy' : y = 1 := by linarith [hx.1,hy.2]
    simpa [hx',hy',abs_sub_comm (f 0)] using hu
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hd
  have hx' : x = 1 := by linarith [hy.1,hx.2]
  have hy' : y = 0 := by linarith [hy.1,hx.2]
  simpa [hx',hy'] using hu

#print axioms holder
end
end KiwiLean.P4a.Moving
