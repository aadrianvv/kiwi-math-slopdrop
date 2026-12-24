import KiwiLean.R411.TerminalJets

/-! # The initial interval for the second terminal order -/
namespace KiwiLean.R411.Terminal
open Collar Set MeasureTheory Real
open Spline (D sigma D_eval)

variable {n : ℕ} {a τ d x L : ℝ} {F : ℝ → ℝ}

theorem second_D (hn : 2 ≤ n) :
    D n (n-2) = sigma n * (0.5-1/(4*((n:ℝ)-1))) := by
  have he := quadratic_eval (show 0 < n-1 by omega) 1
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_sub,show 1+1 = 2 from rfl,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,one_pow,D_eval (by omega) (by omega),
    show (1:ℝ)/2 = 0.5 by norm_num] at he

theorem second_splice_gain_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ)
    (hd : d ∈ Icc (0:ℝ) (0.5-0.8/n)) :
    loss n (2*τ) d * D n (n-2) ≤ τ*d^2/2 := by
  have hn0 : 0 < n := by omega
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : (2*d)^(n-2) ≤ 0.25 := by
    have h1 : 2*d ≤ Real.exp (-(1.6/n)) := by
      linarith [hd.2,Real.add_one_le_exp (-(1.6/n)),show (1.6:ℝ)/n = 2*(0.8/n) by ring]
    have h2 : ((n-2:ℕ):ℝ) * -(1.6/n) ≤ -1.5 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
      field_simp
      linarith
    have h3 : 4 ≤ Real.exp 1.5 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
      norm_num [Finset.sum_range_succ,Nat.factorial]
    refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) hd.1) h1 (n-2)).trans ?_
    rw [←Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr h2).trans ?_
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hD : D n (n-2) ≤ sigma n * 0.5 := by
    rw [second_D (by omega)]
    have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by unfold sigma; positivity)
  have he : loss n (2*τ) d * (sigma n * 0.5) = τ*d^2 * (2*(2*d)^(n-2)) := by
    rw [loss,sigma,mul_pow,show d^n = d^(n-2)*d^2 by rw [←pow_add,Nat.sub_add_cancel (by omega : 2 ≤ n)],
      show (2:ℝ)^(n-1) = 2^(n-2)*2 by rw [←pow_succ,show n-2+1 = n-1 by omega]]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left hD (by have := hd.1; unfold loss; positivity)).trans ?_
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ τ*d^2 by positivity)]

theorem second_splice_value (hn : 2 ≤ n) (hf : ContDiff ℝ (n-1:ℕ) F)
    (hd : 0 ≤ d) (hz : iteratedDeriv (n-1) F d = 0) (a : ℝ) :
    iteratedDeriv (n-2) (splice (n-1) d a F) 0 =
      iteratedDeriv (n-2) F d - a*d^2/2 := by
  rw [splice_jet hf (by omega),show n-1-(n-2) = 1 by omega,splice,intervalIntegral.integral_symm]
  have h : (∫ t in (0:ℝ)..d, splice 0 d a (deriv (iteratedDeriv (n-2) F)) t) =
      ∫ t in (0:ℝ)..d, loss 1 a (d-t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd]
    intro t ht
    rw [splice,←iteratedDeriv_succ,show n-2+1 = n-1 by omega,max_eq_left ht.2,
      hz,zero_add,max_eq_left (sub_nonneg.mpr ht.2)]
    simp [loss]
  rw [h,integral_loss,loss]
  norm_num [Nat.factorial]
  ring

theorem second_splice_endpoint_of_hundred (hn : 100 ≤ n) (hL : 2 ≤ L) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc (0:ℝ) (0.5-0.8/n))
    (hz : iteratedDeriv (n-1) F d = 0) :
    ∃ G : ℝ → ℝ, JetClass n τ 0 L G ∧
      |iteratedDeriv (n-2) F d| ≤ |iteratedDeriv (n-2) G 0| := by
  let a := if 0 ≤ iteratedDeriv (n-2) F d then -τ else τ
  have ha : |a| ≤ τ := by unfold a; split <;> simp [abs_of_nonneg hl]
  have hd' : d ∈ Icc 0 L := ⟨hd.1,by linarith [hd.2,show (0:ℝ) ≤ 0.8/n by positivity]⟩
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
  have hj := left_bound (by omega : n-2 < n) hL (hg.mono hu)
  have hh : (1+ε)*|iteratedDeriv (n-2) G 0| = |iteratedDeriv (n-2) F d| + τ*d^2/2 := by
    unfold G
    rw [iteratedDeriv_div_const,abs_div,abs_of_pos hv,mul_div_cancel₀ _ hv.ne',
      second_splice_value (by omega) hf.1 hd.1 hz]
    have := mul_nonneg hl (sq_nonneg d)
    unfold a
    split
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  have hgain : ε * D n (n-2) ≤ τ*d^2/2 := second_splice_gain_of_hundred hn hl hd
  linarith only [hh,hgain,mul_le_mul_of_nonneg_left hj hp]

theorem second_splice_gain (hn : 256 ≤ n) (hτ : 0 ≤ τ)
    (hd : d ∈ Icc (0:ℝ) (0.5-0.8/n)) :
    loss n (2*τ) d * D n (n-2) ≤ τ*d^2/2 :=
  second_splice_gain_of_hundred (by omega) hτ hd

theorem second_splice_endpoint (hn : 256 ≤ n) (hL : 2 ≤ L) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc (0:ℝ) (0.5-0.8/n))
    (hz : iteratedDeriv (n-1) F d = 0) :
    ∃ G : ℝ → ℝ, JetClass n τ 0 L G ∧
      |iteratedDeriv (n-2) F d| ≤ |iteratedDeriv (n-2) G 0| :=
  second_splice_endpoint_of_hundred (by omega) hL hl hu hf hd hz

#print axioms second_splice_endpoint_of_hundred
end KiwiLean.R411.Terminal
