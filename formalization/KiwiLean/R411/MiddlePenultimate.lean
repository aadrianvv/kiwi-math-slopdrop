import KiwiLean.R411.ExactQuadraticMean

/-! # The penultimate derivative in the middle half of the interval -/
namespace KiwiLean.R411.Terminal
open Set
open Spline (sigma)

variable {n : ℕ} {τ v : ℝ} {F : ℝ → ℝ}

theorem middle_upper (hn : 2 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) 0.5) :
    iteratedDeriv (n-1) F v ≤ sigma n/(2*n) + τ*(0.5+1/(2*n)) := by
  have hv' : v ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hvs : v^2 ≤ 0.25 := by nlinarith [hv.1,hv.2]
  rcases hn.eq_or_lt with h|h
  · subst n
    have hl : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
    have hu : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
    have hd (t : ℝ) : HasDerivAt F (iteratedDeriv (2-1) F t) t := by
      rw [show (2-1:ℕ) = 1 by rfl,iteratedDeriv_one]
      exact (hf.1.differentiable (by norm_num) t).hasDerivAt
    have h1 := (abs_le.mp (quadratic_remainder hv' hl hd hf.2.2)).2
    have h2 := (abs_le.mp (quadratic_remainder hv' hu hd hf.2.2)).1
    rw [show sigma 2 = 4 by norm_num [sigma,Nat.factorial]]
    linarith only [h1,h2,(abs_le.mp (hf.2.1 _ hu)).2,(abs_le.mp (hf.2.1 _ hl)).1,
      mul_le_mul_of_nonneg_left hvs hτ,hτ]
  have hh : iteratedDeriv (n-1) F v - τ*0.5 ≤ sigma (n-1) + τ/(2*(((n-1:ℕ):ℝ)+1)) := by
    refine exact_quadratic_mean (c := -2*v*τ) (by omega) hf.1 hf.2.1 ?_
    intro t ht
    have ha : |v-t| ≤ t^2-2*v*t+0.5 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (t-v-0.5),sq_nonneg (t-v+0.5)]
    have hl := (le_abs_self _).trans (hf.2.2 v hv' _ ht)
    linarith only [hl,mul_le_mul_of_nonneg_left ha hτ]
  rw [sigma_prev hn,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_add_cancel] at hh
  linarith only [hh,show τ/(2*n) = τ*(1/(2*n)) by ring]

theorem middle_abs (hn : 2 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) 0.5) :
    |iteratedDeriv (n-1) F v| ≤ sigma n/(2*n) + τ*(0.5+1/(2*n)) := by
  have hh : JetClass n τ (-1) 1 (fun t => -1*F t) := by
    refine ⟨contDiff_const.mul hf.1,fun t ht => by simpa using hf.2.1 _ ht,?_⟩
    intro x hx y hy
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,←mul_sub,abs_mul,abs_neg,
      abs_one,one_mul]
    exact hf.2.2 _ hx _ hy
  have h := middle_upper hn hτ hh hv
  rw [iteratedDeriv_const_mul_field,neg_one_mul] at h
  exact abs_le.mpr ⟨by linarith,middle_upper hn hτ hf hv⟩

theorem middle_bound {d L : ℝ} (hn : 2 ≤ n) (hτ : 0 ≤ τ) (hL : 2 ≤ L)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc 0.5 (L/2)) :
    |iteratedDeriv (n-1) F d| ≤ sigma n/(2*n) + τ*(0.5+1/(2*n)) := by
  let c := max 1 d
  let v := c-d
  have hc : c+1 ≤ L := by
    rw [←le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [hd.2])
  have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : c+(-1)*t ∈ Icc (0:ℝ) L :=
    ⟨by linarith [ht.2,show 1 ≤ c from le_max_left _ _],by linarith [ht.1]⟩
  have hv : v ∈ Icc (0:ℝ) 0.5 := by
    refine ⟨sub_nonneg.mpr (le_max_right _ _),sub_le_iff_le_add.mpr ?_⟩
    exact max_le (by linarith [hd.1]) (le_add_of_nonneg_left (by positivity))
  have hs : |(-1:ℝ)| = 1 := by norm_num
  have h := middle_abs hn hτ (hf.move (by omega) hs hm) hv
  rwa [moved_abs hf (by omega) hs,show c+-1*v=d by unfold v; ring] at h

#print axioms middle_bound
end KiwiLean.R411.Terminal
