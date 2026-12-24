import KiwiLean.R552.BlockVacancyTilt

/-! # The uniform complete-bipartite block variance bound of TRANSFER §4 -/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

def blockVacancyMean (d : ℕ) (x : ℝ) : ℝ := finiteMoment (blockVacancyPGF d x) d 1

def blockVacancyVariance (d : ℕ) (x : ℝ) : ℝ :=
  finiteMoment (blockVacancyPGF d x) d 2 - (blockVacancyMean d x)^2

private theorem bernoulli_mean_var_le {s : Multiset ℝ}
    (hs : ∀ a ∈ s, 0 ≤ a ∧ a ≤ 1) :
    0 ≤ bernoulliMean s ∧ 0 ≤ bernoulliVariance s ∧ bernoulliVariance s ≤ bernoulliMean s := by
  induction s using Multiset.induction_on with
  | empty => simp [bernoulliMean,bernoulliVariance]
  | cons a t ih =>
    obtain ⟨h0,hv,hvμ⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    obtain ⟨ha,haU⟩ := hs a (Multiset.mem_cons_self _ _)
    have hV0 : 0 ≤ a*(1-a) := mul_nonneg ha (sub_nonneg.mpr haU)
    have hVa : a*(1-a) ≤ a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith only [ha] : 1-a ≤ 1) ha
    simp only [bernoulliMean,bernoulliVariance,Multiset.map_cons,Multiset.sum_cons] at *
    exact ⟨add_nonneg ha h0,add_nonneg hV0 hv,add_le_add hVa hvμ⟩

private theorem blockVacancy_mean_le_second (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    blockVacancyMean d x ≤ finiteMoment (blockVacancyPGF d x) d 2 := by
  simp only [blockVacancyMean,finiteMoment,pow_one]
  refine Finset.sum_le_sum fun t ht => ?_
  have htD : t ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hCoeff : 0 ≤ (blockVacancyPGF d x).coeff t := by
    rw [blockVacancy_coeff htD]
    have hZ := matchValue_pos (blockGraph 1 d) hx
    positivity
  have htR : (t:ℝ) ≤ (t:ℝ)^2 := by
    cases t with
    | zero => norm_num
    | succ t =>
      have H : (1:ℝ) ≤ t+1 := by have H0 : (0:ℝ) ≤ t := Nat.cast_nonneg _; linarith
      rw [Nat.cast_succ,pow_two]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ (t:ℝ)+1)
  exact mul_le_mul_of_nonneg_left htR hCoeff

theorem blockVacancy_variance_lower {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    blockVacancyMean d x*((d:ℝ)-blockVacancyMean d x)/(3*d) ≤ blockVacancyVariance d x := by
  let P := blockVacancyPGF d x
  let m := blockVacancyMean d x
  let v := blockVacancyVariance d x
  let m₂ := finiteMoment P d 2
  let m₃ := finiteMoment P d 3
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨s,hcard,hs,hP⟩ := blockVacancyPGF_factors d hx
  have hmoms := bernoulliPGF_moments s
  rw [hcard,← hP] at hmoms
  have hm₀ : finiteMoment P d 0 = 1 := hmoms.1
  have hm₁ : m = bernoulliMean s := hmoms.2.1
  have hm₂ : m₂ = m^2+bernoulliVariance s := by rw [hm₁]; exact hmoms.2.2.1
  have hv : v = bernoulliVariance s := by change m₂-m^2 = _; linarith only [hm₂]
  have hm₂' : m₂ = m^2+v := hm₂.trans (congrArg (m^2+·) hv.symm)
  have hm₃ : m₃ = m^3+3*m*v+bernoulliThird s := by rw [hm₁,hv]; exact hmoms.2.2.2
  have hBern : ∀ a ∈ s, 0 ≤ a ∧ a ≤ 1 := fun a ha => ⟨(hs a ha).1.le,(hs a ha).2.le⟩
  have ⟨hm0,hv0,_⟩ := bernoulli_mean_var_le hBern
  rw [← hm₁] at hm0
  rw [← hv] at hv0
  have hW := bernoulliThird_le_variance hBern
  rw [← hv] at hW
  have hR := blockVacancy_moment_relations d x
  change x*m₂ = (d:ℝ)*finiteMoment P d 0-m ∧
        x*m₃ = (d:ℝ)*finiteMoment P d 0+((d:ℝ)-1)*m-m₂ at hR
  rw [hm₀,mul_one] at hR
  have hCov : x*(m₃-m*m₂) = (d:ℝ)-m-v := by
    have H := congrArg (m*·) hR.1
    nlinarith only [H,hR.2,hm₂']
  have hMc : m₃-m*m₂ ≤ (2*m+1)*v := by rw [hm₃,hm₂']; linarith only [hW]
  have hMain := mul_le_mul_of_nonneg_left hMc hx.le
  have hM : (d:ℝ)-m ≤ (1+x*(2*m+1))*v := by
    rw [hCov] at hMain
    linarith only [hMain]
  have hExtra : m*(2*m+1) ≤ 3*m₂ := by
    have hM1 := blockVacancy_mean_le_second d hx.le
    change m ≤ m₂ at hM1
    nlinarith only [hM1,hm₂',hv0]
  have hDen : m*(1+x*(2*m+1)) ≤ 3*(d:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hExtra hx.le
    linarith only [H,hR.1,hm0]
  change m*((d:ℝ)-m)/(3*d) ≤ v
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ m*((1+x*(2*m+1))*v) := mul_le_mul_of_nonneg_left hM hm0
    _ = (m*(1+x*(2*m+1)))*v := (mul_assoc _ _ _).symm
    _ ≤ 3*(d:ℝ)*v := mul_le_mul_of_nonneg_right hDen hv0
    _ = _ := by ring

theorem blockVacancy_mean_variance_bounds (d : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ blockVacancyMean d x ∧ 0 ≤ blockVacancyVariance d x ∧
      blockVacancyVariance d x ≤ blockVacancyMean d x := by
  obtain ⟨s,hcard,hs,hP⟩ := blockVacancyPGF_factors d hx
  have hm := bernoulliPGF_moments s
  rw [hcard,← hP] at hm
  obtain ⟨_,hμ,h₂,_⟩ := hm
  unfold blockVacancyVariance blockVacancyMean
  rw [hμ,h₂,add_sub_cancel_left]
  exact bernoulli_mean_var_le (fun a ha => ⟨(hs a ha).1.le,(hs a ha).2.le⟩)

theorem blockVacancy_tilt_lower_of_factor {d : ℕ} {x L : ℝ} (hx : 0 < x) (hL : 0 < L)
    {s : ℝ} (hs : blockVacancyMean d x ≤ s) (hν : (d:ℝ)/L ≤ d-blockVacancyMean d x) :
    (d:ℝ)/(L*(1+s)^2) ≤ x := by
  let m := blockVacancyMean d x
  let v := blockVacancyVariance d x
  have ⟨hm0,hv0,hvμ⟩ := blockVacancy_mean_variance_bounds d hx
  have hm0' : 0 ≤ m := hm0
  have hs' : m ≤ s := hs
  have hs0 : 0 ≤ s := hm0'.trans hs'
  have hMs : finiteMoment (blockVacancyPGF d x) d 2 ≤ (1+s)^2 := calc
    _ = m^2+v := by dsimp [v,blockVacancyVariance,m]; ring
    _ ≤ m^2+m := add_le_add_right hvμ _
    _ ≤ s^2+s := add_le_add (pow_le_pow_left₀ hm0' hs' 2) hs'
    _ ≤ _ := by nlinarith only [hs0]
  obtain ⟨p,hcard,_,hP⟩ := blockVacancyPGF_factors d hx
  have h0 := (bernoulliPGF_moments p).1
  rw [hcard,← hP] at h0
  have H := (blockVacancy_moment_relations d x).1
  rw [h0,mul_one] at H
  have H' := mul_le_mul_of_nonneg_left hMs hx.le
  rw [H] at H'
  change (d:ℝ)-blockVacancyMean d x ≤ x*(1+s)^2 at H'
  have HT := (div_le_iff₀ hL).mp (hν.trans H')
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [HT])

theorem blockVacancy_tilt_lower {d : ℕ} {x : ℝ} (hx : 0 < x)
    {s : ℝ} (hs : blockVacancyMean d x ≤ s) (hν : (d:ℝ)/6 ≤ d-blockVacancyMean d x) :
    (d:ℝ)/(6*(1+s)^2) ≤ x := blockVacancy_tilt_lower_of_factor hx (by norm_num) hs hν

#print axioms blockVacancy_variance_lower
#print axioms blockVacancy_tilt_lower

end KiwiLean.R552
