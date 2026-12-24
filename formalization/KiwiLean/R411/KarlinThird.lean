import KiwiLean.R411.ThirdOuter
import KiwiLean.R411.TerminalTest
import KiwiLean.R411.KarlinAllOrders

/-! # The third-last derivative, all caps, n ≥ 17 -/
namespace KiwiLean.R411
open Set Terminal
open Spline (sigma)
variable {n : ℕ} {τ L : ℝ}

namespace Third
open Spline

theorem root_two (hn : 17 ≤ n) :
    ∃ μ : ℝ, 1 ≤ μ ∧ μ^n = 2 ∧ μ-1 ≤ 0.73/n := by
  let μ := Real.exp (Real.log 2/n)
  have hn0 : 0 < n := by omega
  have hm : 1 ≤ μ := Real.one_le_exp_iff.mpr (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
  have he : μ^n = 2 := by
    rw [show μ = _ from rfl,←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Real.exp_log (by norm_num)]
  refine ⟨μ,hm,he,?_⟩
  have hn' : 17 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ 0.695 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h := Real.add_one_le_exp (-(Real.log 2/n))
  rw [Real.exp_neg,←one_div,le_div_iff₀ (by positivity)] at h
  change (-_+1)*μ ≤ 1 at h
  rw [le_div_iff₀ (by positivity)]
  field_simp at h
  nlinarith

theorem witness (hn : 17 ≤ n) (hu : n < 100) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ limit n (1-cutoff n) (sigma n) ≤
      |iteratedDeriv (n-3) f 0| := by
  obtain ⟨_,_,_,_,_,_,hp,hamp,ht⟩ := certificate hn hu
  obtain ⟨μ,hm,he,hm'⟩ := root_two hn
  let u := testPoint n
  let w := μ*u
  have hn0 : 0 < n := by omega
  have hμ : 0 < μ := by linarith
  have hw : u ≤ w := le_mul_of_one_le_left hp.le hm
  let f := fun t => (-1+283/320) + candidate 0 u w n t
  have hj (k : ℕ) (hk : 0 < k) (t : ℝ) :
      iteratedDeriv k f t = iteratedDeriv k (candidate 0 u w n) t :=
    iteratedDeriv_const_add hk _
  refine ⟨f,admissible_of_test ⟨contDiff_const.add (candidate_smooth _ _ _ _ hn0),?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨hl,hh⟩ := two_knot_half (by omega : 2 ≤ n) hp.le hm he hx
    have h1 := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(n-1)) hl
    have h2 := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^(n-1))
    change 2^(n-1)*profile 0 u w n x ≤ 2^(n-1)*((μ-1)*((μ*u)^n/2)) at h2
    rw [show 2^(n-1)*((μ-1)*((μ*u)^n/2)) = (μ-1)*(2*u)^n/2 by
      rw [mul_pow,he,mul_pow,show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hn0]]
      ring] at h2
    unfold f candidate
    rw [abs_le]
    constructor <;> linarith only [h1,h2,hamp,
      mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (2*testPoint n)^n)]
  · intro x y
    rw [hj _ (by omega),hj _ (by omega)]
    exact candidate_sharp hp.le hw _ hn0 _ _
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [normalized hn,hj _ (by omega),candidate_jet _ _ _ _ _ (by omega),jetAt,
    ite_eq_right (by omega : ¬ n-3 = 0),sub_zero,show n-(n-3)=3 by omega,
    abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hs,
    show |(Nat.factorial 3:ℝ)| = 6 by norm_num [Nat.factorial],div_mul_eq_mul_div,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine ht.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  refine le_trans ?_ (neg_le_abs _)
  have he' : profile 0 u w 3 0 = -2*u^3+(μ*u)^3 := by
    simp [profile,hinge,show 0 ≤ u from hp.le,show 0 ≤ w from hp.le.trans hw,w]
  rw [he',mul_pow]
  have h3 := pow_le_pow_left₀ hμ.le (show μ ≤ 1+0.73/n by linarith) 3
  linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (testPoint n)^3)]

theorem high (hn : 17 ≤ n) (hu : n < 100) (hL : 2 ≤ L) :
    EndpointDominates n (n-3) L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (by omega : n-3 < n) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · subst d
    exact ⟨G,hg,hbound⟩
  rcases le_total d (cutoff n) with h'|h'
  · obtain ⟨H,hH,hm⟩ := near hn hu ⟨h,h'⟩ hL hg
    exact ⟨H,hH,fun x hx => (hbound x hx).trans hm.le⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  obtain ⟨ha,hb,hc,_⟩ := certificate hn hu
  have hs : 0 < sigma n := by unfold sigma; positivity
  have h1 := outer hn hs.le hL hg (v := 1-cutoff n) ⟨by linarith,by linarith⟩
    ⟨by linarith,hd.2⟩ hz
  obtain ⟨H,hh,hH⟩ := witness hn hu
  exact ⟨H,hh.restrict L,fun x hx => (hbound x hx).trans (h1.trans hH)⟩

end Third

theorem karlin_third_last_of_seventeen (hn : 17 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n (n-3) τ '' Icc (-1:ℝ) 1) (pointSup n (n-3) τ 1) ∧
      pointSup n (n-3) τ 1 = pointSup n (n-3) τ (-1) := by
  rcases le_or_gt 100 n with hu|hu
  · exact karlin_third_last_of_hundred hu hτ
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he (Third.high hn hu (by linarith))
  exact karlin_of_cap (by omega) hτ h (Third.low hn hτ h)

theorem karlin_third_last_of_eighteen (hn : 18 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n (n-3) τ '' Icc (-1:ℝ) 1) (pointSup n (n-3) τ 1) ∧
      pointSup n (n-3) τ 1 = pointSup n (n-3) τ (-1) :=
  karlin_third_last_of_seventeen (by omega) hτ

#print axioms karlin_third_last_of_seventeen
end KiwiLean.R411
