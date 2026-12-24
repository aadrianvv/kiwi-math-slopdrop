import KiwiLean.R411.CentralParameters

/-! # The short central interval at smaller caps

The mass factor in (11) has square at most 4.5 r/n. Retaining that
factor gives the required decay as n grows with r fixed.
-/
namespace KiwiLean.R411.Central
open Real

variable {N K B β t d D δ H x : ℝ} {r : ℕ}

theorem mass_cost (hn : 256 ≤ N) (hr : 4 ≤ r) (hu : (r:ℝ) ≤ 0.1*N)
    (hx : 0 ≤ x) (hx' : x^2 ≤ 4.5*r/N) :
    x^(r-2) ≤ (if r = 4 then 1 else 0.46) * (4.5*r/N) := by
  have hn' : 0 < N := by linarith
  by_cases h : r = 4
  · rw [ite_eq_left h,one_mul,show r-2 = 2 by omega]
    exact hx'
  rw [ite_eq_right h,show r-2 = r-4+2 by omega,pow_add]
  refine mul_le_mul ?_ hx' (sq_nonneg _) (by norm_num)
  by_cases h' : r = 5
  · subst r
    have hh : x^2 ≤ 0.1 := hx'.trans ((div_le_iff₀ hn').mpr (by norm_num; linarith))
    norm_num
    nlinarith
  have hh : x^2 ≤ 0.46 := hx'.trans ((div_le_iff₀ hn').mpr (by linarith))
  exact (pow_le_pow_of_le_one hx (by nlinarith) (by omega : 2 ≤ r-4)).trans hh

private theorem factor_cost (hr : 4 ≤ r) (hk : 230 ≤ K) (hrk : (r:ℝ) ≤ K)
    (hB : B ≤ 1.06*r) (hb : 0 ≤ β) (hb' : β ≤ 1) (hδ : δ ≤ 1/K)
    (hw : (r:ℝ)/2 ≤ t*(2-d)) :
    1 + min B (4*H) * (1/r + √(δ*factor K β t d)) ≤
      (if r = 4 then 1.7 else 2.7)*√(r:ℝ) := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hk0 : 0 < K := by linarith
  have hf : 0 ≤ factor K β t d := by unfold factor; positivity
  split
  next h =>
    subst r
    norm_num at hB hw ⊢
    have hv : factor K β t d ≤ 0.09*K := by
      have h1 : (2*K+3)*β/(2*K+1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : √((2*K+3)*β/(t*(2-d))) ≤ 0.1*K := by
        rw [Real.sqrt_le_iff,div_le_iff₀ (by linarith)]
        exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg K)]⟩
      unfold factor
      linarith
    have f : √(δ*factor K β t d) ≤ 0.3 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num,(mul_le_mul hδ hv hf (by positivity)).trans ?_⟩
      field_simp
      norm_num
    have h := mul_le_mul ((min_le_left B (4*H)).trans hB) (add_le_add_right f (1/4))
      (by positivity) (by positivity)
    have he : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    linarith only [h,he]
  have hs : 2 ≤ √(r:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have f : √(δ*factor K β t d) ≤ 1.5/√(r:ℝ) := by
    rw [Real.sqrt_le_iff,div_pow,Real.sq_sqrt hr0.le,le_div_iff₀ hr0,mul_assoc]
    refine ⟨by positivity,?_⟩
    refine (mul_le_mul hδ (factor_upper (by linarith) hr0 hrk hb' hw)
      (mul_nonneg hf hr0.le) (by positivity)).trans ?_
    field_simp
    norm_num
  have h := mul_le_mul ((min_le_left B (4*H)).trans hB) (add_le_add_right f (1/r))
    (by positivity) (by positivity)
  have he : (r:ℝ)*(1.5/√(r:ℝ)) = 1.5*√(r:ℝ) := by
    rw [←mul_div_assoc,div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt hr0.le]
  linarith only [h,he,mul_one_div (r:ℝ) (r:ℝ),div_self hr0.ne',hs]

private theorem pre_cost (hn : 256 ≤ N) (hr : 4 ≤ r) (hD : 1.4*N*r ≤ D)
    (hd : 0.55 ≤ d) (h4 : r = 4 → 0.82 ≤ d ∧ 1.47*N*r ≤ D) :
    √((2-d)/(d*D)) ≤ (if r = 4 then 1 else 1.4)/(√N * √(r:ℝ)) := by
  have hn0 : 0 < N := by linarith
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hp : 0 < d*D := mul_pos (by linarith) hD0
  rw [Real.sqrt_le_iff,div_pow,mul_pow,Real.sq_sqrt hn0.le,Real.sq_sqrt hr0.le,
    div_le_div_iff₀ hp (by positivity)]
  split
  next h =>
    obtain ⟨hd',hD'⟩ := h4 h
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ N*r)]⟩
  exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ N*r)]⟩

#print axioms mass_cost

theorem envelope_cap (hn : 256 ≤ N) (hr : 4 ≤ r) (hu : (r:ℝ) ≤ 0.1*N)
    (hk : 230 ≤ K) (hrk : (r:ℝ) ≤ K) (hB : B ≤ 1.06*r)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hδ : δ ≤ 1/K)
    (hw : (r:ℝ)/2 ≤ t*(2-d)) (hD : 1.4*N*r ≤ D)
    (hd : 0.55 ≤ d) (hd' : d ≤ 1) (h4 : r = 4 → 0.82 ≤ d ∧ 1.47*N*r ≤ D)
    (hs : (1-d)^2 ≤ 2*r/N) (hl : ((r:ℝ)-1)*d ≤ β*t) (ht : β*t ≤ (r:ℝ)-1) :
    envelope r B β K H d t D δ ≤ 0.49*r/N := by
  have hn0 : 0 < N := by linarith
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hr2 : 0 < (r:ℝ)-2 := by linarith
  let x := 1 - (β*t-1)/((r:ℝ)-2)
  have hx : 0 ≤ x := by unfold x; rw [sub_nonneg,div_le_iff₀ hr2]; linarith
  have hx' : x ≤ 1.5*(1-d) := by
    unfold x
    rw [sub_le_comm,le_div_iff₀ hr2]
    nlinarith
  have hx2 : x^2 ≤ 4.5*r/N := by
    refine (pow_le_pow_left₀ hx hx' 2).trans ?_
    rw [mul_pow]
    rw [le_div_iff₀ hn0] at hs ⊢
    linarith only [hs]
  have h := mass_cost hn hr hu hx hx2
  have hf := factor_cost (H := H) hr hk hrk hB hb hb' hδ hw
  have hp := pre_cost hn hr hD hd h4
  have he : 16 ≤ √N := Real.le_sqrt_of_sq_le (by linarith)
  unfold envelope energy
  refine le_trans (mul_le_mul hf
    (mul_le_mul hp h (pow_nonneg hx _) (by split <;> positivity))
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hx _)) (by split <;> positivity)) ?_
  split <;> field_simp <;> linarith

#print axioms envelope_cap
end KiwiLean.R411.Central
