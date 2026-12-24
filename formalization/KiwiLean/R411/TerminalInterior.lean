import KiwiLean.R411.TerminalJets

/-! # A quadratic majorant for the penultimate derivative

A linear combination of orders n and n+1 produces the majorant
x²−2vx in the penultimate derivative. This only uses a mean-value
point, without any simplex integration.
-/
namespace KiwiLean.R411.Terminal
open Set Polynomial Polynomial.Chebyshev
open Spline (sigma eval_iterated_deriv)

variable {n : ℕ} {v τ a x : ℝ} {F : ℝ → ℝ}

theorem T_bound (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) : |(T ℝ n).eval x| ≤ 1 := by
  conv => lhs; rw [←Real.cos_arccos hx.1 hx.2,T_real_cos]
  exact Real.abs_cos_le_one _

theorem upper_penultimate_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) (0.5+0.4/n)) :
    iteratedDeriv (n-1) F v ≤ sigma n/(2*n) + τ*(0.5+1.47/n) := by
  have hn0 : 0 < n := by omega
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hs' : 0 < sigma (n+1) := by unfold sigma; positivity
  have hv0 := hv.1
  have hv' : v ≤ 0.504 := hv.2.trans (by
    rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith)
  have hvs : v^2 ≤ 0.25+0.41/n := by
    have hh := hv.2
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)] at hh
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ v+0.5 by linarith)]
  let b := 2*τ/sigma (n+1)
  let c := 2*v*τ/sigma n
  let G := fun t => b*(T ℝ (n+1:ℕ)).eval t
  let H := fun t => c*(T ℝ n).eval t
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hg : ContDiff ℝ (n-1:ℕ) G := contDiff_const.mul (Alternation.smooth_eval _ _)
  have hh : ContDiff ℝ (n-1:ℕ) H := contDiff_const.mul (Alternation.smooth_eval _ _)
  have he : b+c ≤ 1.02*(τ/sigma n) := by
    unfold b c
    rw [sigma_step hn0]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hv' (show 0 ≤ τ*((n:ℝ)+1) by positivity),
      mul_le_mul_of_nonneg_right hn' hτ,hτ]
  have hbound (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      |F x + G x - H x| ≤ 1 + 1.02*(τ/sigma n) := by
    have hb' : |G x| ≤ b := by
      unfold G
      rw [abs_mul,abs_of_nonneg hb]
      exact mul_le_of_le_one_right hb (T_bound _ hx)
    have hc' : |H x| ≤ c := by
      unfold H
      rw [abs_mul,abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (T_bound _ hx)
    linarith only [he,hb',hc',hf.2.1 _ hx,abs_sub (F x+G x) (H x),abs_add_le (F x) (G x)]
  obtain ⟨t,ht,ht'⟩ := mean_le (by omega : 0 < n-1) ((hf.1.add hg).sub hh) hbound
  erw [iteratedDeriv_sub (hf.1.add hg).contDiffAt hh.contDiffAt] at ht'
  erw [iteratedDeriv_add hf.1.contDiffAt hg.contDiffAt] at ht'
  unfold G H at ht'
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,eval_iterated_deriv,
    eval_iterated_deriv] at ht'
  dsimp only at ht'
  rw [quadratic_eval hn0,penultimate_eval hn0,sigma_prev (by omega)] at ht'
  have h1 : b * (sigma (n+1) * (t^2/2 - 1/(4*n))) = τ*t^2 - τ/(2*n) := by
    unfold b
    field_simp
    ring
  have h2 : c * (sigma n * t) = 2*v*τ*t := by unfold c; field_simp
  have h3 : (1+1.02*(τ/sigma n))*(sigma n/(2*n)) = sigma n/(2*n) + 0.51*(τ/n) := by
    field_simp
    ring
  rw [h1,h2,h3] at ht'
  have ha : |v-t| ≤ t^2-2*v*t+0.5+0.41/n := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t-v-0.5),sq_nonneg (t-v+0.5)]
  have hl := (le_abs_self _).trans (hf.2.2 v ⟨by linarith,by linarith⟩ _ ht)
  have ha' := mul_le_mul_of_nonneg_left ha hτ
  have h4 : τ/(2*n) + 0.51*(τ/n) + τ*(0.41/n) ≤ τ*(1.47/n) := by
    field_simp
    linarith
  linarith only [ht',hl,ha',h4]

theorem abs_penultimate_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) (0.5+0.4/n)) :
    |iteratedDeriv (n-1) F v| ≤ sigma n/(2*n) + τ*(0.5+1.47/n) := by
  have hh : JetClass n τ (-1) 1 (fun t => -1*F t) := by
    refine ⟨contDiff_const.mul hf.1,fun t ht => by simpa using hf.2.1 _ ht,?_⟩
    intro x hx y hy
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,←mul_sub,abs_mul,abs_neg,
      abs_one,one_mul]
    exact hf.2.2 _ hx _ hy
  have h := upper_penultimate_of_hundred hn hτ hh hv
  rw [iteratedDeriv_const_mul_field,neg_one_mul] at h
  exact abs_le.mpr ⟨by linarith,upper_penultimate_of_hundred hn hτ hf hv⟩

theorem far_bound_of_hundred {d L : ℝ} (hn : 100 ≤ n) (hτ : 0 ≤ τ) (hL : 2 ≤ L)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc ((0.5:ℝ)-0.4/n) (L/2)) :
    |iteratedDeriv (n-1) F d| ≤ sigma n/(2*n) + τ*(0.5+1.47/n) := by
  let c := max 1 d
  let v := c-d
  have hc : c+1 ≤ L := by
    rw [←le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [hd.2])
  have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : c+(-1)*t ∈ Icc (0:ℝ) L :=
    ⟨by linarith [ht.2,show 1 ≤ c from le_max_left _ _],by linarith [ht.1]⟩
  have hv : v ∈ Icc (0:ℝ) (0.5+0.4/n) := by
    refine ⟨sub_nonneg.mpr (le_max_right _ _),sub_le_iff_le_add.mpr ?_⟩
    exact max_le (by linarith [hd.1]) (le_add_of_nonneg_left (by positivity))
  have hs : |(-1:ℝ)| = 1 := by norm_num
  have h := abs_penultimate_of_hundred hn hτ (hf.move (by omega) hs hm) hv
  rwa [moved_abs hf (by omega) hs,show c+-1*v=d by unfold v; ring] at h

theorem upper_penultimate (hn : 256 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) (0.5+0.4/n)) :
    iteratedDeriv (n-1) F v ≤ sigma n/(2*n) + τ*(0.5+1.47/n) :=
  upper_penultimate_of_hundred (by omega) hτ hf hv

theorem abs_penultimate (hn : 256 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) (0.5+0.4/n)) :
    |iteratedDeriv (n-1) F v| ≤ sigma n/(2*n) + τ*(0.5+1.47/n) :=
  abs_penultimate_of_hundred (by omega) hτ hf hv

theorem far_bound {d L : ℝ} (hn : 256 ≤ n) (hτ : 0 ≤ τ) (hL : 2 ≤ L)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc ((0.5:ℝ)-0.4/n) (L/2)) :
    |iteratedDeriv (n-1) F d| ≤ sigma n/(2*n) + τ*(0.5+1.47/n) :=
  far_bound_of_hundred (by omega) hτ hL hf hd

#print axioms far_bound_of_hundred
end KiwiLean.R411.Terminal
