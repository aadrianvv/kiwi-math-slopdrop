import KiwiLean.R411.ExactQuadraticMean
import KiwiLean.R411.TerminalTrapezoid

/-! # Exact center bounds for the third-last derivative -/
namespace KiwiLean.R411.Third
open Set Terminal
open Spline (sigma)
variable {n m : ℕ} {τ v b c : ℝ} {F g h j : ℝ → ℝ}

theorem exact_center (hm : 2 ≤ m) (hf : ContDiff ℝ m F)
    (hu : ∀ t ∈ Icc (-1:ℝ) 1, |F t| ≤ 1)
    (hb : ∀ t ∈ Icc (-1:ℝ) 1,
      |iteratedDeriv m F t - iteratedDeriv m F 0 - c*t| ≤ b*t^2) :
    |iteratedDeriv m F 0| ≤ sigma m + b/(2*((m:ℝ)+1)) := by
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, |s| = 1 ∧ s*iteratedDeriv m F 0 = |iteratedDeriv m F 0| := by
    rcases le_total 0 (iteratedDeriv m F 0) with h|h
    · exact ⟨1,abs_one,by simp [abs_of_nonneg h]⟩
    exact ⟨-1,by norm_num,by simp [abs_of_nonpos h]⟩
  rw [←he]
  refine exact_quadratic_mean (F := fun t => s*F t) (c := -s*c) hm
    (contDiff_const.mul hf) (fun t ht => by rw [abs_mul,hs,one_mul]; exact hu t ht) ?_
  intro t ht
  rw [iteratedDeriv_const_mul_field]
  have hh := neg_le_abs (s*(iteratedDeriv m F t - iteratedDeriv m F 0 - c*t))
  rw [abs_mul,hs,one_mul] at hh
  linarith only [hb t ht,hh]

theorem cubic_center (ht : v ∈ Icc (-1:ℝ) 1)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : ∀ t, HasDerivAt h (j t) t)
    (hl : ∀ t ∈ Icc (-1:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, |j t-j u| ≤ τ*|t-u|) :
    |g v - g 0 - h 0*v| ≤ (|j 0|/2+τ/6)*v^2 := by
  let R := fun t => g (v*t) - h 0*(v*t) - j 0*(v*t)^2/2
  have hr (t : ℝ) : HasDerivAt R ((h (v*t)-h 0-j 0*(v*t))*v) t := by
    have hu := (hasDerivAt_id' t).const_mul v
    convert (((hg (v*t)).comp t hu).sub (hu.const_mul (h 0))).sub
      (((hu.pow 2).const_mul (j 0)).div_const 2) using 1
    · rfl
    norm_num
    ring
  have hb (t : ℝ) : HasDerivAt (fun y => τ*v^2*y^3/6) (τ*(v*t)^2/2) t := by
    convert (((hasDerivAt_id' t).pow 3).const_mul (τ*v^2)).div_const 6 using 1
    norm_num
    ring
  have he (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) :
      |(h (v*t)-h 0-j 0*(v*t))*v| ≤ τ*(v*t)^2/2 := by
    have hv := abs_le.mpr ht
    have hv' : v*t ∈ Icc (-1:ℝ) 1 := by
      rw [mem_Icc,←abs_le,abs_mul,abs_of_nonneg ht'.1]
      exact (mul_le_of_le_one_left ht'.1 hv).trans ht'.2
    have h1 := quadratic_remainder (d := 0) ⟨by norm_num,by norm_num⟩ hv' hh hl
    rw [sub_zero] at h1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans h1
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hp := right_mono h0 h1 h0.2 (fun t => (hb t).add (hr t))
    (fun t ht _ => by linarith [(abs_le.mp (he t ht)).1])
  have hm := right_mono h0 h1 h0.2 (fun t => (hb t).sub (hr t))
    (fun t ht _ => by linarith [(abs_le.mp (he t ht)).2])
  simp only [Pi.add_apply,Pi.sub_apply,R,mul_zero,mul_one] at hp hm
  rw [abs_le]
  constructor
  · linarith only [hp,mul_le_mul_of_nonneg_right (neg_le_abs (j 0)) (sq_nonneg v)]
  linarith only [hm,mul_le_mul_of_nonneg_right (le_abs_self (j 0)) (sq_nonneg v)]

theorem centers (hn : 17 ≤ n) (hτ : 0 ≤ τ) (hf : JetClass n τ (-1) 1 F) :
    |iteratedDeriv (n-2) F 0| ≤ sigma (n-2) + τ/(4*((n:ℝ)-1)) ∧
    |iteratedDeriv (n-3) F 0| ≤ sigma (n-3) +
      (sigma n/(2*n)+0.173*τ+τ/3)/(4*((n:ℝ)-2)) := by
  have hn' : 17 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < (n:ℝ)-2 := by linarith
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  let g := iteratedDeriv (n-3) F
  let h := iteratedDeriv (n-2) F
  let j := iteratedDeriv (n-1) F
  have hg (t : ℝ) : HasDerivAt g (h t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-3) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-3+1 = n-2 by omega] at hg
  have hh (t : ℝ) : HasDerivAt h (j t) t := by
    have hh := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-2) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-2+1 = n-1 by omega] at hh
  constructor
  · have hb (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : |h t - h 0 - j 0*t| ≤ τ/2*t^2 := by
      simpa only [sub_zero,div_mul_eq_mul_div] using quadratic_remainder h0 ht hh hf.2.2
    refine (exact_center (by omega : 2 ≤ n-2)
      (hf.1.of_le (by exact_mod_cast (show n-2 ≤ n-1 by omega))) hf.2.1 hb).trans_eq ?_
    rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,show (n:ℝ)-2+1=n-1 by ring]
    field_simp
    ring
  have hj : |j 0| ≤ sigma n/(2*n)+0.173*τ := by
    obtain ⟨s,hs,he⟩ : ∃ s : ℝ, |s| = 1 ∧ s*j 0 = |j 0| := by
      rcases le_total 0 (j 0) with h|h
      · exact ⟨1,abs_one,by simp [abs_of_nonneg h]⟩
      exact ⟨-1,by norm_num,by simp [abs_of_nonpos h]⟩
    have h1 : s*j 0 - τ/12 ≤ sigma (n-1) + (3*τ)/(2*(((n-1:ℕ):ℝ)+1)) := by
      refine exact_quadratic_mean (F := fun t => s*F t) (c := 0) (by omega)
        (contDiff_const.mul hf.1) (fun t ht => by rw [abs_mul,hs,one_mul]; exact hf.2.1 t ht) ?_
      intro t ht
      rw [iteratedDeriv_const_mul_field]
      have h2 := le_abs_self (s*(j 0-j t))
      rw [abs_mul,hs,one_mul] at h2
      have h3 := hf.2.2 0 h0 t ht
      rw [zero_sub,abs_neg] at h3
      have h4 : |t| ≤ 3*t^2+1/12 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (t-1/6),sq_nonneg (t+1/6)]
      linarith only [h2,h3,mul_le_mul_of_nonneg_left h4 hτ]
    rw [he,sigma_prev (by omega),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_add_cancel] at h1
    have h2 : (3*τ)/(2*n) ≤ 0.089*τ := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith only [h1,h2,hτ]
  refine (exact_center (by omega : 2 ≤ n-3)
    (hf.1.of_le (by exact_mod_cast (show n-3 ≤ n-1 by omega))) hf.2.1
    (fun _ ht => cubic_center ht hg hh hf.2.2)).trans ?_
  rw [Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat,show (n:ℝ)-3+1=n-2 by ring]
  apply add_le_add le_rfl
  rw [←sub_le_iff_le_add] at hj
  rw [le_div_iff₀ (by positivity)] at hj
  field_simp
  linarith only [hj]

#print axioms centers
end KiwiLean.R411.Third
