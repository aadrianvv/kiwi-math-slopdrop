import KiwiLean.R411.TerminalSplice

/-! # Recentering the affine extension of the last jet

The correction from the slope a is one signed monomial. Subtracting
its value at zero keeps the full oscillation cost to a single Taylor
error on each side of the prescribed interval.
-/
namespace KiwiLean.R411.Terminal
open Collar Set MeasureTheory Real
open Spline (sigma)
variable {n m : ℕ} {a τ d x L : ℝ} {F : ℝ → ℝ}

theorem splice_delta (hf : ContDiff ℝ m F) (hx : x ∈ Icc 0 d) (a : ℝ) :
    splice m d a F x - splice m d 0 F x = (-1:ℝ)^m * loss (m+1) a (d-x) := by
  induction m generalizing F x with
  | zero =>
    simp [splice,loss,max_eq_left hx.2,max_eq_left (sub_nonneg.mpr hx.2)]
  | succ m ih =>
    have hg := (smooth_succ.mp hf).2
    rw [←sub_sub_sub_cancel_right _ _ (F x),splice_difference hf,splice_difference hf,
      neg_sub_neg,←neg_sub]
    erw [←intervalIntegral.integral_sub
        (((smooth_splice hg d a).continuous.sub hg.continuous).intervalIntegrable _ _)
        (((smooth_splice hg d 0).continuous.sub hg.continuous).intervalIntegrable _ _)]
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
    have he : (∫ t in x..d, splice m d a (deriv F) t - splice m d 0 (deriv F) t) =
        ∫ t in x..d, (-1:ℝ)^m * loss (m+1) a (d-t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.2]
      exact fun _ ht => ih hg ⟨hx.1.trans ht.1,ht.2⟩
    rw [he,intervalIntegral.integral_const_mul,integral_loss,pow_succ]
    ring

theorem recentered (hn : 2 ≤ n) (hl : 0 ≤ τ) (ha : |a| = τ) (hd : d ∈ Icc 0 L)
    (hf : JetClass n τ 0 L F) :
    ∃ G, JetClass n τ 0 L G ∧ ∀ k : ℕ, 0 < k →
      (1+loss n τ d) * |iteratedDeriv k G 0| = |iteratedDeriv k (splice (n-1) d a F) 0| := by
  let ε := loss n τ d
  let B := (-1:ℝ)^(n-1) * loss n a d
  let G := fun t => (-B + splice (n-1) d a F t)/(1+ε)
  have he (k : ℕ) (hk : 0 < k) (t : ℝ) : iteratedDeriv k G t =
      iteratedDeriv k (splice (n-1) d a F) t / (1+ε) := by
    unfold G
    rw [iteratedDeriv_div_const,iteratedDeriv_const_add hk]
  have hp : 0 ≤ ε := by have := hd.1; unfold ε loss; positivity
  have hv : 0 < 1+ε := by linarith
  refine ⟨G,⟨(contDiff_const.add (smooth_splice hf.1 d a)).div_const _,?_,?_⟩,?_⟩
  · intro t ht
    unfold G
    rw [abs_div,abs_of_pos hv,div_le_one hv]
    rcases le_total t d with h|h
    · have hb (s : ℝ) (hs : s ∈ Icc 0 d) :
            |iteratedDeriv (n-1) F d - iteratedDeriv (n-1) F s| ≤ τ*(d-s) := by
        have hh := hf.2.2 d hd s ⟨hs.1,hs.2.trans hd.2⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hh
      have h1 := splice_bound hf.1 ⟨ht.1,h⟩ hb
      have h2 := splice_delta hf.1 ⟨ht.1,h⟩ a
      rw [Nat.sub_add_cancel (by omega : 0 < n)] at h1 h2
      have h3 : |(-1:ℝ)^(n-1) * loss n a (d-t) - B| = ε - loss n τ (d-t) := by
        have hl' : 0 ≤ d-t := sub_nonneg.mpr h
        have hu := pow_le_pow_left₀ hl' (sub_le_self d ht.1) n
        unfold B ε loss
        rw [←mul_sub,←sub_div,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_div,abs_mul,ha,abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonneg (by positivity)]
        ring
      rw [show -B+splice (n-1) d a F t = F t + (splice (n-1) d 0 F t - F t) +
        ((-1:ℝ)^(n-1) * loss n a (d-t) - B) by linarith only [h2]]
      refine (abs_add_le _ _).trans ?_
      rw [h3]
      linarith only [h1,hf.2.1 t ht,abs_add_le (F t) (splice (n-1) d 0 F t - F t)]
    rw [splice_right hf.1 h]
    refine (abs_add_le _ _).trans ?_
    have hj : |B| = ε := by
      unfold B ε loss
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_div,abs_mul,ha,abs_pow,
        abs_of_nonneg hd.1,abs_of_nonneg (by positivity)]
    rw [abs_neg,hj]
    linarith [hf.2.1 t ht]
  · intro t ht u hu
    rw [he _ (by omega),he _ (by omega),←sub_div,abs_div,abs_of_pos hv]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans
      (splice_lip hf.1 hd ha.le hf.2.2 t ht u hu)
  intro k hk
  rw [he k hk,abs_div,abs_of_pos hv,mul_div_cancel₀ _ hv.ne']

theorem half_splice (hn : 2 ≤ n) (hL : 2 ≤ L) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc (0:ℝ) 0.5) :
    ∃ G : ℝ → ℝ, JetClass n τ 0 L G ∧
      |iteratedDeriv (n-1) F d| ≤ |iteratedDeriv (n-1) G 0| := by
  let a := if 0 ≤ iteratedDeriv (n-1) F d then τ else -τ
  have ha : |a| = τ := by unfold a; split <;> simp [abs_of_nonneg hl]
  obtain ⟨G,hg,he⟩ := recentered hn hl ha ⟨hd.1,by linarith [hd.2]⟩ hf
  refine ⟨G,hg,?_⟩
  have hj := left_bound (by omega : n-1 < n) hL (hg.mono hu)
  rw [penultimate_D (by omega)] at hj
  have hh : (1+loss n τ d)*|iteratedDeriv (n-1) G 0| = |iteratedDeriv (n-1) F d| + τ*d := by
    rw [he _ (by omega),splice_top hf.1,max_eq_left hd.1,sub_zero,max_eq_left hd.1]
    have := mul_nonneg hl hd.1
    unfold a
    split
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  have hgain : loss n τ d * sigma n ≤ τ*d := by
    rw [show loss n τ d * sigma n = τ*d * (2*d)^(n-1) by
      rw [loss,sigma,mul_pow,show d^n = d^(n-1)*d by rw [←pow_succ,Nat.sub_add_cancel (by omega : 0 < n)]]
      field_simp]
    exact mul_le_of_le_one_right (mul_nonneg hl hd.1)
      (pow_le_one₀ (by linarith [hd.1]) (by linarith [hd.2]))
  have hp : 0 ≤ loss n τ d := by have := hd.1; unfold loss; positivity
  linarith only [hh,hgain,mul_le_mul_of_nonneg_left hj hp]

#print axioms half_splice
end KiwiLean.R411.Terminal
