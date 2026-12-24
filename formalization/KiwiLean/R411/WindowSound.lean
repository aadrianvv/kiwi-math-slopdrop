import KiwiLean.R411.RationalWindows

/-! # Soundness of the rational stationary point certificate -/
namespace KiwiLean.R411.RationalJets
open Set Polynomial Polynomial.Chebyshev
open Spline (sigma)
variable {n k : ℕ} {x τ C : ℝ} {F : ℝ → ℝ} {A B l y s : ℚ}

theorem valid.sound (v : valid n k A B l y s) (hk : k+1 < n) (hl : 0 ≤ τ)
    (hu : τ ≤ sigma n) (hf : JetClass n τ (-1) 1 F)
    (hz : iteratedDeriv (k+1) F x = 0)
    (hC : 0 < C) (hA : (A:ℝ) ≤ C) (hB : (B:ℝ)*τ ≤ sigma n*C)
    (hx : (l:ℝ) ≤ x) (hx' : x ≤ ((1-(1-y)/s:ℚ):ℝ)) :
    |iteratedDeriv k F x| ≤ C := by
  let z := values n y (n-k)
  let c := z.2.1 / z.2.2
  let e := z.1 - c*z.2.1
  obtain ⟨hy,hy',hs,hm,hc,ha,hb⟩ := v
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hp : 0 < (s:ℝ) := by linarith
  have hm' : 1+(y:ℝ) ≤ s*(1+(l:ℝ)) := by exact_mod_cast hm
  push_cast at hx'
  rw [le_sub_comm,div_le_iff₀ hp] at hx'
  have hh (t : ℝ) : x-(y:ℝ)/s+(s:ℝ)⁻¹*t = x+(t-y)/s := by ring
  have ht (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : x-(y:ℝ)/s+(s:ℝ)⁻¹*t ∈ Icc (-1:ℝ) 1 := by
    rw [hh]
    constructor
    · rw [←sub_le_iff_le_add',le_div_iff₀ hp]
      linarith [ht.1,mul_le_mul_of_nonneg_left hx hp.le]
    rw [←le_sub_iff_add_le',div_le_iff₀ hp]
    linarith [ht.2]
  have hg := hf.transform (by omega : 0 < n) ht
  rw [abs_of_pos (inv_pos.mpr hp),inv_pow] at hg
  have he : x-(y:ℝ)/s+(s:ℝ)⁻¹*y = x := by rw [hh]; ring
  have h1 : ((s:ℝ)^n)⁻¹ * τ ≤ sigma n := by
    rw [←div_eq_inv_mul]
    exact (div_le_self hl (one_le_pow₀ hs')).trans hu
  have h2 : iteratedDeriv (k+1) (rescale (x-(y:ℝ)/s) (s:ℝ)⁻¹ F) y = 0 := by
    rw [rescale_jet hf.1 (by omega),he,hz,mul_zero]
  have hm₀ : (y:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by exact_mod_cast hy,by exact_mod_cast hy'⟩
  obtain ⟨h0,h3,h4⟩ := values_cast (by omega : 0 < n) (Nat.add_sub_of_le (by omega : k ≤ n)) y
  have H := stationary hk h1 hg hm₀ h2 (c := c) (e := e) (B := C/(s:ℝ)^k)
    (by rw [←h0,←h3,neg_mul,←sub_eq_add_neg]; simp only [e,Rat.cast_sub,Rat.cast_mul];rfl)
    (by rw [←h3,←h4,neg_mul,←sub_eq_add_neg]
        exact_mod_cast (show z.2.1-c*z.2.2=0 from hc)) (by positivity)
    (by
      have ha' : (s:ℝ)^k * |(e:ℝ)| ≤ (amplitude n c : ℝ) * (A:ℝ) := by
        exact_mod_cast (show s^k * |e| ≤ amplitude n c * A from ha)
      rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
      have hpos : 0 ≤ (amplitude n c : ℝ) := by
        unfold amplitude
        rw [Rat.cast_max,Rat.cast_one]
        exact zero_le_one.trans (le_max_left _ _)
      exact ha'.trans (mul_le_mul_of_nonneg_left hA hpos))
    (by
      have hb' : (s:ℝ)^k * |(e:ℝ)| ≤ (B:ℝ) * s^n := by
        exact_mod_cast (show s^k * |e| ≤ B * s^n from hb)
      rw [←div_eq_inv_mul,←mul_div_assoc,←mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hb' hl,
        mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (s:ℝ)^n)])
  rw [rescale_jet hf.1 (by omega),he,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hp),
    inv_pow,←div_eq_inv_mul,div_le_div_iff_of_pos_right (by positivity)] at H
  exact H

theorem covers.sound {t : List (ℕ × ℕ)} (h : covers n k A B l t = true)
    (hk : k+1 < n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) (hf : JetClass n τ (-1) 1 F)
    (hz : iteratedDeriv (k+1) F x = 0)
    (hC : 0 < C) (hA : (A:ℝ) ≤ C) (hB : (B:ℝ)*τ ≤ sigma n*C)
    (hx : (l:ℝ) ≤ x) (hx' : x ≤ 1) (hstrict : (l:ℝ) < x ∨ l = 0) :
    |iteratedDeriv k F x| ≤ C := by
  induction t generalizing l with
  | nil =>
    have hh : (1:ℚ) ≤ l := of_decide_eq_true h
    have hh' : 1 ≤ (l:ℝ) := by exact_mod_cast hh
    rcases hstrict with hv|rfl
    · linarith
    norm_num at hh'
  | cons u t ih =>
    obtain ⟨a,b⟩ := u
    rw [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt x ((1-(1-(a:ℚ)/1000)/((b:ℚ)/10000):ℚ):ℝ) with h'|h'
    · exact h.1.sound hk hl hu hf hz hC hA hB hx h'
    exact ih h.2 h'.le (Or.inl h')

#print axioms covers.sound
end KiwiLean.R411.RationalJets
