import KiwiLean.P6b.SpreadPositive
import KiwiLean.P6b.ExtremalScale

/-! Translate integer splits with a controlled factorial product to
the positive-offset branch of both original extremal problems. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Deletion KiwiLean.P6b.Extremes Finset Filter
open scoped Topology
noncomputable section

variable {t : ℕ} {p d ε : ℝ} {H : ℝ → ℝ} {N j : ℕ → ℕ}

theorem split_extrema {n : ℕ} (hn : 0 < n) (m : Fin (t+1) → ℕ)
    (hs : ∑ i, m i = n) (hc : ((∑ i, (m i)^2 : ℕ):ℝ) ≤ cap p n*(n:ℝ)^2) :
    (∏ i, (m i).factorial) ≤ fPlus n (1-p) ∧
      fMinus n p * (∏ i, (m i).factorial) ≤ n.factorial := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hcap : cap p n*(n:ℝ)^2 = p*(n:ℝ)^2 + (1-p)*n := by
    unfold cap
    rw [add_mul,sq,← mul_assoc ((1-p)/(n:ℝ)),div_mul_cancel₀ _ hn'.ne']
  rw [hcap] at hc
  constructor
  · obtain ⟨c,e,hR,hcount,hfac⟩ := realizes_layers m hs
    have H : 2*(c:ℝ) + ((∑ i, (m i)^2 : ℕ):ℝ) = (n:ℝ)^2 := by exact_mod_cast hcount
    have hfeas : (1-p)*(n.choose 2:ℝ) ≤ c := by
      rw [Nat.cast_choose_two]
      linarith only [H,hc]
    exact hfac.trans (le_csSup (bounded_extensions n (1-p)) ⟨c,hR,hfeas⟩)
  · obtain ⟨c,e,hR,hcount,hfac⟩ := disjoint_chains m hs.symm
    have H : 2*(c:ℝ) + n = ((∑ i, (m i)^2 : ℕ):ℝ) := by exact_mod_cast hcount
    have hfeas : (c:ℝ) ≤ p*(n.choose 2:ℝ) := by
      rw [Nat.cast_choose_two]
      linarith only [H,hc]
    have hmin : fMinus n p ≤ e := Nat.sInf_le ⟨c,hR,hfeas⟩
    exact (Nat.mul_le_mul_right _ hmin).trans hfac

/-- A common bounded integer cost K. In the zero-offset star
construction K=h+1; in a feasible complete split K=1. -/
theorem witness_bounds {K : ℕ} {W : ℕ → ℕ} {r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hB : ∀ᶠ i in atTop, 0 < movingB t H p (N i))
    (hw : Tendsto (fun i ↦ ((W i:ℝ) / (N i).factorial) / movingB t H p (N i))
      atTop (𝓝 r))
    (hf : ∀ᶠ i in atTop, W i ≤ K * fPlus (N i) (1-p) ∧
      fMinus (N i) p * W i ≤ K * (N i).factorial) (hε : 0 < ε) :
    ∀ᶠ i in atTop, r/K-ε ≤ plusRatio t H p (N i) ∧
      minusRatio t H p (N i) ≤ (r/K)⁻¹+ε := by
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hpos := div_pos hr hK'
  have hh := hw.div_const (K:ℝ)
  filter_upwards [hB,hf,hh.eventually_const_lt hpos,
    hh.eventually_const_lt (sub_lt_self _ hε),
    (hh.inv₀ hpos.ne').eventually_lt_const (lt_add_of_pos_right _ hε)]
    with i hb hfi hp h₁ h₂
  constructor
  · refine h₁.le.trans ?_
    rw [div_le_iff₀ hK',plusRatio,div_mul_eq_mul_div,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) hb.le
    rw [mul_comm]
    exact_mod_cast hfi.1
  · refine le_trans ?_ h₂.le
    rw [minusRatio,← one_div,le_div_iff₀ hp,← mul_div_assoc,div_le_iff₀ hK',
      one_mul,mul_assoc,mul_div_cancel₀ _ hb.ne',← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast hfi.2

theorem positive_bounds (h : Scalar.Profile H) (ht : 2 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-(N i:ℝ)*smallMass t (cap p (N i))) atTop (𝓝 d))
    (hd' : 0 < d) (hε : 0 < ε) :
    ∀ᶠ i in atTop, Real.exp (-(gamma t p)*d)-ε ≤ plusRatio t H p (N i) ∧
      minusRatio t H p (N i) ≤ (Real.exp (-(gamma t p)*d))⁻¹+ε := by
  obtain ⟨m,_,he,hw⟩ := positive h ht hl hu hN ((cap_tendsto p).comp hN) hd hd'
  let W (i : ℕ) := ∏ k, (m i k).factorial
  have hh : Tendsto (fun i ↦ ((W i:ℝ) / (N i).factorial) / movingB t H p (N i))
      atTop (𝓝 (Real.exp (-(gamma t p)*d))) := by
    simpa only [W,Nat.cast_prod,movingB,Function.comp_apply] using hw
  have hf : ∀ᶠ i in atTop, W i ≤ 1 * fPlus (N i) (1-p) ∧
      fMinus (N i) p * W i ≤ 1 * (N i).factorial := by
    filter_upwards [he,hN.eventually (eventually_gt_atTop 0)] with i hi hn
    simp only [one_mul]
    exact split_extrema hn (m i) hi.1 hi.2
  simpa only [Nat.cast_one,div_one] using witness_bounds (K := 1) zero_lt_one (Real.exp_pos _)
    (hN.eventually (movingB_pos H (by omega : 1 ≤ t) hl hu)) hh hf hε

#print axioms positive_bounds
end
end KiwiLean.P6b.Spread
