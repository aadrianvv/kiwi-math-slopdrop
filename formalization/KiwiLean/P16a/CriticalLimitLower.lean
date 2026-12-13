module

public import KiwiLean.P16a.CriticalPool
public import KiwiLean.P16a.DenseLower
public import KiwiLean.P16a.Moderate
public import KiwiLean.P16a.Uniform

/-! Lower transfer for a moving critical parameter. A finite set of pool
exponents suffices in every bounded part of the transition. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime

/-- Turn pointwise thresholds into a uniform estimate on a bounded interval
by rounding down the squared parameter on a fixed mesh. -/
private lemma pool_mesh {u J z : ℕ → ℝ} {η M : ℝ} (he : 0 < η)
    (hp : ∀ c γ : ℝ, √2 < c → 1/2 < γ → γ < c^2/4 →
      ∀ᶠ n : ℕ in atTop, c ≤ u n → γ * J n ≤ z n) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ u n → 0 ≤ J n → 1/2+η/4 < (u n)^2/4 → (u n)^2/4 ≤ M →
      (1-2*η) * ((u n)^2/4) * J n ≤ z n := by
  let d := η / 16
  have hd : 0 < d := by unfold d; positivity
  let I := Finset.range (⌊M / d⌋₊+1)
  have hl : ∀ᶠ n : ℕ in atTop, ∀ k ∈ I, 0 ≤ u n → 1/2 < k*d-d → k*d ≤ (u n)^2/4 →
      (k*d-d)*J n ≤ z n := by
    refine I.eventually_all.mpr fun k _ => ?_
    by_cases h : 1/2 < k*d-d
    · have h₀ : 2 < 4*((k:ℝ)*d) := by linarith
      have h₁ := sqrt_lt_sqrt (by norm_num) h₀
      have h₂ : k*d-d < (√(4*((k:ℝ)*d)))^2 / 4 := by
        rw [sq_sqrt (by linarith)]
        linarith
      have h' := hp _ _ h₁ h h₂
      exact h'.mono fun _ hh hu _ hk => hh (sqrt_le_iff.mpr ⟨hu,by linarith⟩)
    · exact Eventually.of_forall fun _ _ h' => (h h').elim
  filter_upwards [hl] with n hh hu hJ h₁ h₂
  let R := (u n)^2/4
  let k := ⌊R/d⌋₊
  have hk : k ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right h₂ hd.le)))
  have hlo : k*d ≤ R := (le_div_iff₀ hd).mp (Nat.floor_le (by unfold R; positivity))
  have hhi : R < ((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  change 1/2+η/4 < R at h₁
  have hγ : 1/2 < k*d-d := by unfold d at *; linarith only [he,hhi,h₁]
  have hR : (1-2*η)*R ≤ k*d-d := by
    have := mul_le_mul_of_nonneg_left (show 1/2 ≤ R by linarith) he.le
    unfold d at *
    linarith only [this,hhi,he]
  exact (mul_le_mul_of_nonneg_right hR hJ).trans (hh k hk hu hγ hlo)

private lemma critical_compare {L J U η : ℝ} (hL : 0 < L) (hJ : 0 < J)
    (hU : 0 < U) (hu : U/L ≤ η) (hη : η ≤ 1/8) :
    (U/√(L*J))^2/4*J ≤ L * B (1-U/L) ∧
    (1-4*η) * (L * B (1-U/L)) ≤ (1-2*η) * ((U/√(L*J))^2/4)*J := by
  obtain ⟨hl,hh⟩ := B_near_one (div_pos hU hL) (by linarith)
  have he : (U/√(L*J))^2/4*J = L * ((U/L)^2/4) := by
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
  have ha := mul_le_mul_of_nonneg_left hl hL.le
  have hb : (1-2*η) * B (1-U/L) ≤ (U/L)^2/4 := by
    have hp := B_nonneg (1-U/L)
    have h₁ := (le_div_iff₀ (by linarith : 0 < 4*(1-2*(U/L)))).mp hh
    linarith only [h₁,mul_le_mul_of_nonneg_right hu hp]
  rw [mul_assoc (1-2*η),he]
  refine ⟨ha,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-2*η by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (show 1-4*η ≤ (1-2*η)*(1-2*η) by
    nlinarith [sq_nonneg η]) (B_nonneg (1-U/L))
  rw [mul_assoc] at h₂
  linarith only [mul_le_mul_of_nonneg_left (h₂.trans h₁) hL.le]

private lemma dense_compare {L J U η : ℝ} (hL : 0 < L) (hJ : 2 ≤ J) (hj : J = log L)
    (hU : 0 < U) (he : 0 < η) (hη : η ≤ 1/8)
    (h : (U/√(L*J))^2/4 ≤ 1/2+η/4) :
    (1-2*η) * ((U/√(L*J))^2/4)*J ≤ (1-η)*log (U+J) := by
  have hj' : 0 < J := by linarith
  rw [mul_assoc]
  rcases le_total (√L) U with h₁ | h₁
  · have hl := log_le_log (sqrt_pos_of_pos hL) (show √L ≤ U + J by linarith)
    rw [log_sqrt hL.le,← hj] at hl
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-2*η by linarith)
    have he' : (1-2*η)*((U/√(L*J))^2/4) ≤ (1-η)/2 := by
      nlinarith only [hh,sq_nonneg η,he]
    linarith only [mul_le_mul_of_nonneg_right he' hj'.le,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-η by linarith)]
  · have hsmall : (U/√(L*J))^2/4*J ≤ 1/4 := by
      have hh := pow_le_pow_left₀ hU.le h₁ 2
      rw [sq_sqrt hL.le] at hh
      rw [div_pow,sq_sqrt (by positivity)]
      field_simp
      linarith only [hh]
    have hl := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ U+J by linarith)
    have hl' : 1/4 ≤ log (U+J) := by linarith only [hl,log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 1-2*η by linarith),
      mul_le_mul_of_nonneg_left hl' (show 0 ≤ 1-η by linarith),he]

private lemma combine_lower {L J U η ε z : ℝ} (hL : 0 < L) (hJ : 2 ≤ J) (hj : J = log L)
    (hU : 0 < U) (hu : U/L ≤ η) (he : 0 < η) (hη : η ≤ 1/8) (he' : 4*η ≤ ε)
    (hd : (1-η)*log (U+J) ≤ z)
    (hp : 1/2+η/4 < (U/√(L*J))^2/4 → (U/√(L*J))^2/4 ≤ 200000/η →
      (1-2*η)*((U/√(L*J))^2/4)*J ≤ z)
    (hz : |z-L*B (1-U/L)| ≤ 200000*J) :
    (1-ε)*max (L*B (1-U/L)) (log (U+J)) ≤ z := by
  have hj' : 0 < J := by linarith
  have hb := mul_nonneg hL.le (B_nonneg (1-U/L))
  have hl := log_nonneg (show 1 ≤ U+J by linarith)
  refine (mul_le_mul_of_nonneg_right (show 1-ε ≤ 1-4*η by linarith)
    (le_max_of_le_left hb)).trans ?_
  rw [mul_max_of_nonneg _ _ (by linarith)]
  refine max_le ?_ ((mul_le_mul_of_nonneg_right (by linarith : 1-4*η ≤ 1-η) hl).trans hd)
  obtain ⟨hlow,hhigh⟩ := critical_compare hL hj' hU hu hη
  rcases le_or_gt ((U/√(L*J))^2/4) (200000/η) with h | h
  · rcases le_or_gt ((U/√(L*J))^2/4) (1/2+η/4) with hs | hs
    · exact hhigh.trans ((dense_compare hL hJ hj hU he hη hs).trans hd)
    · exact hhigh.trans (hp hs h)
  · have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp h) hj'
    linarith only [hm,mul_le_mul_of_nonneg_left hlow he.le,(abs_le.mp hz).1,
      mul_nonneg he.le hb]

/-- Analytic transfer of the uniform estimate, fixed critical pool bounds
and dense lower estimate to all sublinear logarithmic deficits. -/
theorem critical_limit_lower
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ π n+t n<n)
    (hk : Tendsto (fun n => ((π n+t n:ℕ):ℝ)/n) atTop (𝓝 0))
    (hu : (fun n : ℕ => log ((n:ℝ)/t n)) =o[atTop] (fun n => log n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1-ε)*max (log n * B (log (t n) / log n))
      (log (log ((n:ℝ)/t n) + log (log n))) ≤ log (f (π n+t n) n) := by
  let η := min (ε/4) (1/8)
  have he : 0 < η := lt_min (by positivity) (by norm_num)
  have hη : η ≤ 1/8 := min_le_right _ _
  have he' : 4*η ≤ ε := by linarith only [show η ≤ ε/4 from min_le_left _ _]
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp : ∀ c γ : ℝ, √2 < c → 1/2 < γ → γ < c^2/4 →
      ∀ᶠ n : ℕ in atTop, c ≤ log ((n:ℝ)/t n) / √(log n * log (log n)) →
        γ * log (log n) ≤ log (f (π n+t n) n) := by
    intro c γ hc hγ hγ'
    filter_upwards [ht,critical_pool_uniform hc hγ hγ',hL.eventually_gt_atTop 0] with n ht' hh hl hh'
    change 0 < log n at hl
    have := log_le_log (rpow_pos_of_pos hl γ) (hh (t n) ht'.1 hh')
    rwa [log_rpow hl] at this
  have hm := pool_mesh (u := fun n => log ((n:ℝ)/t n) / √(log n * log (log n)))
    (J := fun n => log (log n)) (z := fun n => log (f (π n+t n) n)) (M := 200000/η) he hp
  filter_upwards [ht, uniform_log, dense_lower_seq ht hk he (by linarith), hm, hL.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hL).eventually_ge_atTop 2,
    hu.tendsto_div_nhds_zero.eventually_lt_const he] with n ht' hz hd hm' hl hj hu'
  obtain ⟨htn,hn⟩ := ht'
  change 0 < log n at hl
  change 2 ≤ log (log n) at hj
  have ht' : 0 < (t n:ℝ) := Nat.cast_pos.mpr htn
  have htn' : (t n:ℝ) < n := Nat.cast_lt.mpr (by omega)
  have hn' := ht'.trans htn'
  have hU := log_pos ((one_lt_div ht').mpr htn')
  have hid : log (t n) / log n = 1 - log ((n:ℝ)/t n)/log n := by
    rw [log_div hn'.ne' ht'.ne',sub_div,div_self hl.ne',sub_sub_cancel]
  rw [hid]
  have hz' := hz (t n) htn hn
  rw [hid] at hz'
  exact combine_lower hl hj rfl hU hu'.le he hη he' hd
    (hm' (by positivity) (by linarith)) hz'

end KiwiLean.P16a
