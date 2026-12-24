import KiwiLean.R411.TerminalTest
import KiwiLean.R411.WindowData

/-! # Two-knot witnesses at n = 5,6 -/
namespace KiwiLean.R411.RationalJets
open Set Spline
variable {n k : ℕ}

def tiny (n k : ℕ) : ℚ := if n=5 then 0.69 else if k=1 then 0.65 else 0.59
def score (n k : ℕ) := tiny n k * d n k

theorem tiny_data (hn : 5 ≤ n) (hu : n ≤ 6) (hk : 1 ≤ k) (hr : k+4 ≤ n) :
    0 < score n k ∧ covers n k (min (d (n-1) k) (score n k)) (score n k) 0 (rows n k) = true := by
  have hb : k ≤ 2 := by omega
  interval_cases n <;> interval_cases k <;> (first | omega | decide +kernel)

theorem first_knots (hn : 5 ≤ n) (hu : n ≤ 6) (hk : 1 ≤ k) (hr : k+4 ≤ n) :
    ∃ u v : ℝ, 0 < u ∧ 1 ≤ v ∧ 2 ≤ v^n ∧ (v-1)*(2*u)^n ≤ 4 ∧
      (score n k:ℝ) ≤ sigma n*((2-v^(n-k))*u^(n-k)/(n-k).factorial) := by
  interval_cases n
  · have he : k = 1 := by omega
    subst k
    exact ⟨0.96,1.149,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num [score,tiny,d,sigma,Nat.factorial]⟩
  refine ⟨0.893,1.1225,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  have hb : k ≤ 2 := by omega
  interval_cases k <;> norm_num [score,tiny,d,sigma,Nat.factorial]

theorem tiny_test (hn : 5 ≤ n) (hu : n ≤ 6) (hk : 1 ≤ k) (hr : k+4 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ (score n k:ℝ) ≤ |iteratedDeriv k f 0| := by
  obtain ⟨u,v,hp,hv,hv',hamp,ht⟩ := first_knots hn hu hk hr
  obtain ⟨μ,hm,he,_⟩ := Terminal.upper_root_two (by omega : 3 ≤ n)
  have hm' : μ ≤ v := le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by linarith) (he.le.trans hv')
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
    obtain ⟨hl,hh⟩ := Terminal.two_knot_half (by omega : 2 ≤ n) hp.le hm he hx
    have h1 := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(n-1)) hl
    have h2 := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^(n-1))
    change 2^(n-1)*profile 0 u w n x ≤ 2^(n-1)*((μ-1)*((μ*u)^n/2)) at h2
    rw [show 2^(n-1)*((μ-1)*((μ*u)^n/2)) = (μ-1)*(2*u)^n/2 by
      rw [mul_pow,he,mul_pow,show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hn0]]
      ring] at h2
    unfold f candidate
    rw [abs_le]
    constructor <;> linarith only [h1,h2,hamp,
      mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (2*u)^n)]
  · intro x y
    rw [hj _ (by omega),hj _ (by omega)]
    exact candidate_sharp hp.le hw _ hn0 _ _
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [hj _ hk,candidate_jet _ _ _ _ _ (by omega),jetAt,
    ite_eq_right (by omega : ¬ k = 0),sub_zero,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,
    abs_one,one_pow,one_mul,abs_of_pos hs,abs_of_pos (by positivity : 0 < ((n-k).factorial:ℝ)),
    div_mul_eq_mul_div,mul_div_assoc]
  refine ht.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hs.le)
  refine le_trans ?_ (neg_le_abs _)
  have he' : profile 0 u w (n-k) 0 = -2*u^(n-k)+(μ*u)^(n-k) := by
    simp [profile,hinge,hp.le,hp.le.trans hw,w,show n-k ≠ 0 by omega]
  rw [he',mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.le hm' (n-k))
    (by positivity : 0 ≤ u^(n-k))]

#print axioms tiny_test
end KiwiLean.R411.RationalJets
