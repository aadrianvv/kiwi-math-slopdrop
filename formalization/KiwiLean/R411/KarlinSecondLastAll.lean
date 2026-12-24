import KiwiLean.R411.SecondLimit

/-! # The second-last derivative for every cap and all n ≥ 3 -/
namespace KiwiLean.R411
open Set Terminal
open Spline (sigma)
variable {n : ℕ} {τ L : ℝ}

namespace Terminal
open Spline

theorem single_knot_width (hn : 3 ≤ n) :
    ∃ u : ℝ, 0 ≤ u ∧ (2*u)^n ≤ 4 ∧ second_limit n (sigma n) ≤ sigma n/2*u^2 := by
  by_cases hl : n ≤ 4
  · interval_cases n
    · exact ⟨0.75,by norm_num,by norm_num,by norm_num [second_limit,sigma,Nat.factorial]⟩
    exact ⟨0.68,by norm_num,by norm_num,by norm_num [second_limit,sigma,Nat.factorial]⟩
  have hn0 : 0 < n := by omega
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  refine ⟨(1+1.35/n)/2,by positivity,?_,?_⟩
  · have hh : 2*((1+1.35/(n:ℝ))/2) ≤ Real.exp (1.35/n) := by
      linarith [Real.add_one_le_exp (1.35/n)]
    refine (pow_le_pow_left₀ (by positivity) hh n).trans ?_
    rw [←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    have he : Real.exp (1.35+0.15) ≤ 4.6 := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
      rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(1.35+0.15) = (3:ℕ)*1 by norm_num,
        Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (by positivity) (show Real.exp 1 ≤ 2.72 by
        linarith [Real.exp_one_lt_d9]) 3).trans (by norm_num)
    rw [Real.exp_add] at he
    linarith only [he,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 0.15)
      (Real.exp_pos 1.35).le]
  rw [second_limit,ite_eq_right (by omega)]
  field_simp
  nlinarith

theorem second_single (hn : 3 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ second_limit n (sigma n) ≤
      |iteratedDeriv (n-2) f 0| := by
  obtain ⟨u,hu,hb,hk⟩ := single_knot_width hn
  have hn0 : 0 < n := by omega
  let f := fun t => (-1+283/320) + candidate 0 0 u n t
  have hj (k : ℕ) (hk : 0 < k) (t : ℝ) :
      iteratedDeriv k f t = iteratedDeriv k (candidate 0 0 u n) t :=
    iteratedDeriv_const_add hk _
  refine ⟨f,admissible_of_test ⟨contDiff_const.add (candidate_smooth _ _ _ _ hn0),?_,?_⟩,?_⟩
  · intro x hx
    have hh : hinge u x ≤ u := max_le (by linarith) hu
    have hh' : 0 ≤ hinge u x := le_max_right _ _
    have hz : hinge 0 x = 0 := max_eq_right (by linarith)
    have hb' : (2*hinge u x)^n ≤ 4 :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans hb
    rw [mul_pow,show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hn0]] at hb'
    unfold f candidate
    rw [profile,hz,zero_pow hn0.ne',abs_le]
    constructor <;> linarith only [hb',show 0 ≤ 2^(n-1)*hinge u x^n by positivity]
  · intro x y
    rw [hj _ (by omega),hj _ (by omega)]
    exact candidate_sharp le_rfl hu _ hn0 _ _
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [hj _ (by omega),candidate_jet _ _ _ _ _ (by omega),jetAt,
    ite_eq_right (by omega : ¬ n-2 = 0),sub_zero,show n-(n-2)=2 by omega,
    abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hs]
  simpa [profile,hinge,hu,Nat.factorial,abs_of_nonneg] using hk

end Terminal

theorem second_high_all (hn : 3 ≤ n) (hL : 2 ≤ L) : EndpointDominates n (n-2) L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (by omega : n-2 < n) (by linarith) hf
  have hs : 0 < sigma n := by unfold sigma; positivity
  rcases hd.1.eq_or_lt with h|h
  · subst d
    exact ⟨G,hg,hbound⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  rcases second_comparison hn hs.le le_rfl hg hL hd hz with ⟨H,hh,hH⟩|h1
  · exact ⟨H,hh,fun x hx => (hbound x hx).trans hH⟩
  obtain ⟨H,hh,hH⟩ := second_single hn
  exact ⟨H,hh.restrict L,fun x hx => (hbound x hx).trans (h1.trans hH)⟩

theorem second_low_all (hn : 3 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    StationaryCap n (n-2) τ := by
  intro F d hf hd hz
  rcases second_comparison hn hl hu hf (by norm_num) ⟨hd.1.le,by linarith [hd.2]⟩ hz with
    ⟨H,hh,hH⟩|h1
  · have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 1+(-1)*t ∈ Icc (0:ℝ) 2 :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have ha : |(-1:ℝ)| = 1 := by norm_num
    refine ⟨_,hh.move (by omega) ha hm,?_⟩
    rwa [moved_abs hh (by omega) ha,show (1:ℝ)+-1*1=0 by norm_num]
  obtain ⟨G,hg,hG⟩ := limit_low hn hl hu
  exact ⟨G,hg,h1.trans hG⟩

theorem karlin_second_last_all (hn : 3 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n (n-2) τ '' Icc (-1:ℝ) 1) (pointSup n (n-2) τ 1) ∧
      pointSup n (n-2) τ 1 = pointSup n (n-2) τ (-1) := by
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he (second_high_all hn (by linarith))
  exact karlin_of_cap (by omega) hτ h (second_low_all hn hτ h)

#print axioms karlin_second_last_all
end KiwiLean.R411
