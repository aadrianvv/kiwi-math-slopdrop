import KiwiLean.R411.FrozenComparison
import KiwiLean.R411.PolynomialCap

/-! # Moving the penultimate derivative maximum to the endpoint

Splice directly with the extremal slope. The cost in the function
bound is at most twice the Taylor error, paid by the jet gain up to
distance 1/2−0.4/n.
-/
namespace KiwiLean.R411.Terminal
open Collar Set MeasureTheory Real
open Spline (D sigma D_step)

variable {n m : ℕ} {a τ d x L : ℝ} {F : ℝ → ℝ}

theorem penultimate_D (hn : 0 < n) : D n (n-1) = sigma n := by
  have he := D_step (show n-1 < n by omega)
  rw [Nat.sub_add_cancel hn,D_self_sigma hn,Nat.cast_sub hn,Nat.cast_one] at he
  apply mul_left_cancel₀ (show 2*(n:ℝ)-1 ≠ 0 by
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn])
  linarith only [he]

theorem splice_estimate (hf : ContDiff ℝ m F) (hx : x ∈ Icc 0 d)
    (ha : |a| ≤ τ)
    (hl : ∀ t ∈ Icc 0 d, |iteratedDeriv m F d - iteratedDeriv m F t| ≤ τ * (d-t)) :
    |splice m d a F x - F x| ≤ loss (m+1) (2*τ) (d-x) := by
  induction m generalizing F x with
  | zero =>
    have hh := hl x hx
    rw [iteratedDeriv_zero] at hh
    rw [splice,max_eq_left hx.2,max_eq_left (sub_nonneg.mpr hx.2),loss]
    norm_num
    have h := abs_add_le (F d-F x) (a*(d-x))
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
    rw [show F d+a*(d-x)-F x = F d-F x+a*(d-x) by ring]
    linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx.2)]
  | succ m ih =>
    rw [splice_difference hf,abs_neg,←integral_loss,←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hx.2
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs]
      simp only [iteratedDeriv_succ'] at hl
      exact ih (smooth_succ.mp hf).2 ⟨hx.1.trans ht.1.le,ht.2⟩ hl
    · exact (show Continuous (fun t => loss (m+1) (2*τ) (d-t)) by
        unfold loss; fun_prop).intervalIntegrable _ _

theorem splice_gain_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ) (hd : d ∈ Icc (0:ℝ) (0.5-0.4/n)) :
    loss n (2*τ) d * sigma n ≤ τ*d := by
  have hn0 : 0 < n := by omega
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : (2*d)^(n-1) ≤ 0.5 := by
    have h1 : 2*d ≤ Real.exp (-(0.8/n)) := by
      linarith [hd.2,Real.add_one_le_exp (-(0.8/n)),
        show (0.8:ℝ)/n = 2*(0.4/n) by ring]
    have h2 : ((n-1:ℕ):ℝ) * -(0.8/n) ≤ -0.75 := by
      rw [Nat.cast_sub hn0,Nat.cast_one]
      field_simp
      linarith
    have h3 : 2 ≤ Real.exp 0.75 := by
      linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.75)]
    refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) hd.1) h1 (n-1)).trans ?_
    rw [←Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr h2).trans ?_
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have he : loss n (2*τ) d * sigma n = τ*d * (2*(2*d)^(n-1)) := by
    rw [loss,sigma,mul_pow,show d^n = d^(n-1)*d by rw [←pow_succ,Nat.sub_add_cancel hn0]]
    field_simp
  rw [he]
  exact mul_le_of_le_one_right (mul_nonneg hτ hd.1) (by linarith)

theorem splice_endpoint_of_hundred (hn : 100 ≤ n) (hL : 2 ≤ L) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc (0:ℝ) (0.5-0.4/n)) :
    ∃ G : ℝ → ℝ, JetClass n τ 0 L G ∧
      |iteratedDeriv (n-1) F d| ≤ |iteratedDeriv (n-1) G 0| := by
  let a := if 0 ≤ iteratedDeriv (n-1) F d then τ else -τ
  have ha : |a| ≤ τ := by unfold a; split <;> simp [abs_of_nonneg hl]
  have hd' : d ∈ Icc 0 L := ⟨hd.1,by linarith [hd.2,show (0:ℝ) ≤ 0.4/n by positivity]⟩
  let ε := loss n (2*τ) d
  have hp : 0 ≤ ε := by have := hd.1; unfold ε loss; positivity
  have hv : 0 < 1+ε := by linarith
  let G := fun t => splice (n-1) d a F t / (1+ε)
  have he (t : ℝ) : iteratedDeriv (n-1) G t =
      iteratedDeriv (n-1) (splice (n-1) d a F) t / (1+ε) := by
    unfold G
    rw [iteratedDeriv_div_const]
  have hg : JetClass n τ 0 L G := by
    refine ⟨(smooth_splice hf.1 d a).div_const _,?_,?_⟩
    · intro t ht
      unfold G
      rw [abs_div,abs_of_pos hv,div_le_one hv]
      rcases le_total t d with h|h
      · have hb (s : ℝ) (hs : s ∈ Icc 0 d) :
            |iteratedDeriv (n-1) F d - iteratedDeriv (n-1) F s| ≤ τ*(d-s) := by
          have hh := hf.2.2 d hd' s ⟨hs.1,hs.2.trans hd'.2⟩
          rwa [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hh
        have h1 := splice_estimate hf.1 ⟨ht.1,h⟩ ha hb
        rw [Nat.sub_add_cancel (by omega : 0 < n)] at h1
        have h2 : |splice (n-1) d a F t - F t| ≤ ε :=
          h1.trans (loss_mono n (by positivity) ⟨ht.1,h⟩)
        have h3 := abs_add_le (splice (n-1) d a F t - F t) (F t)
        rw [sub_add_cancel] at h3
        linarith [hf.2.1 t ht]
      rw [splice_right hf.1 h]
      linarith [hf.2.1 t ht]
    intro t ht u hu'
    rw [he,he,←sub_div,abs_div,abs_of_pos hv]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans
      (splice_lip hf.1 hd' ha hf.2.2 t ht u hu')
  refine ⟨G,hg,?_⟩
  have hj := left_bound (by omega : n-1 < n) hL (hg.mono hu)
  rw [penultimate_D (by omega)] at hj
  have hh : (1+ε)*|iteratedDeriv (n-1) G 0| = |iteratedDeriv (n-1) F d| + τ*d := by
    rw [he,abs_div,abs_of_pos hv,mul_div_cancel₀ _ hv.ne',splice_top hf.1,max_eq_left hd.1,
      sub_zero,max_eq_left hd.1]
    have := mul_nonneg hl hd.1
    unfold a
    split
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  have hgain : ε * sigma n ≤ τ*d := splice_gain_of_hundred hn hl hd
  linarith only [hh,hgain,mul_le_mul_of_nonneg_left hj hp]

theorem splice_gain (hn : 256 ≤ n) (hτ : 0 ≤ τ) (hd : d ∈ Icc (0:ℝ) (0.5-0.4/n)) :
    loss n (2*τ) d * sigma n ≤ τ*d :=
  splice_gain_of_hundred (by omega) hτ hd

theorem splice_endpoint (hn : 256 ≤ n) (hL : 2 ≤ L) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc (0:ℝ) (0.5-0.4/n)) :
    ∃ G : ℝ → ℝ, JetClass n τ 0 L G ∧
      |iteratedDeriv (n-1) F d| ≤ |iteratedDeriv (n-1) G 0| :=
  splice_endpoint_of_hundred (by omega) hL hl hu hf hd

#print axioms splice_endpoint_of_hundred
end KiwiLean.R411.Terminal
