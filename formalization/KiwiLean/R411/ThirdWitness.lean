import KiwiLean.R411.ThirdInterior
import KiwiLean.R411.KarlinSecondLast

/-! # The single-knot test and polynomial witnesses for k = n−3 -/
namespace KiwiLean.R411.Terminal
open Set Spline

variable {n : ℕ} {τ L d : ℝ} {F : ℝ → ℝ}

theorem third_witness (hn : 4 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ sigma n / 48 ≤ |iteratedDeriv (n-3) f 0| := by
  have hn0 : 0 < n := by omega
  refine ⟨candidate 0 0 0.5 n,admissible_of_test ⟨candidate_smooth _ _ _ _ hn0,?_,
    candidate_sharp le_rfl (by norm_num) _ hn0⟩,?_⟩
  · intro x hx
    have hh : 0 ≤ hinge 0.5 x := le_max_right _ _
    have hb : 2^(n-1) * hinge 0.5 x ^ n ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n-1 ≤ n by omega)) (by positivity)) ?_
      rw [←mul_pow]
      have hhi : hinge 0.5 x ≤ 0.5 := max_le (by linarith) (by norm_num)
      exact pow_le_one₀ (by positivity) (by linarith)
    rw [candidate,profile,sub_self,zero_add,abs_le]
    constructor <;> linarith [show 0 ≤ 2^(n-1) * hinge 0.5 x ^ n by positivity]
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [candidate_jet _ _ _ _ _ (by omega),jetAt,ite_eq_right (by omega : ¬ n-3 = 0),
    sub_zero,show n-(n-3)=3 by omega,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_pos hs]
  norm_num [Nat.factorial,profile,hinge]
  linarith

theorem third_D_of_hundred (hn : 100 ≤ n) : 0.15*sigma n ≤ D n (n-3) := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  have h2 : 0.49*sigma n ≤ D n (n-2) := by
    rw [second_D (by omega)]
    field_simp
    linarith
  have he := D_step (by omega : n-3 < n)
  rw [show n-3+1=n-2 by omega,Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 6*n-9 by linarith)
  linarith only [he,mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2*n-5 by linarith),
    mul_le_mul_of_nonneg_right hn' hs.le,hs]

theorem third_low_of_hundred (hn : 100 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    StationaryCap n (n-3) τ := by
  intro F d hf hd hz
  obtain ⟨G,v,hg,hv,hz',he⟩ := stationary_localize (by omega) (by norm_num) hf
    (a := 0) ⟨hd.1.le,by linarith [hd.2]⟩ (by norm_num) hz
  rw [sub_zero] at hv
  rw [show n-3+1=n-2 by omega] at hz'
  have h := third_interior_of_hundred hn hl hg hv hz'
  obtain ⟨H,hh,hH⟩ := terminal_cap_witness_of_hundred hn (by omega) hl hu (third_D_of_hundred hn)
  refine ⟨H,hh,he.le.trans (h.trans (le_trans ?_ hH))⟩
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hv' := mul_le_of_le_one_right hl (pow_le_one₀ hv.1 hv.2 (n := 3))
  rw [show 0.01*sigma n/n = 0.01*(sigma n/n) by ring]
  linarith only [hv',hl,show 0 ≤ sigma n/n by positivity,
    mul_le_of_le_one_left (show 0 ≤ 0.006*(sigma n/n)+0.0054*τ by positivity) hv.2]

theorem third_far_of_hundred (hn : 100 ≤ n) (hL : 2 ≤ L)
    (hf : JetClass n (sigma n) 0 L F) (hd : d ∈ Icc 0.44 (L/2))
    (hz : iteratedDeriv (n-3+1) F d = 0) :
    |iteratedDeriv (n-3) F d| ≤ sigma n/48 := by
  obtain ⟨G,v,hg,hv,hz',he⟩ := stationary_localize (by omega) hL hf hd (by norm_num) hz
  rw [show n-3+1=n-2 by omega] at hz'
  have hn0 : 0 < n := by omega
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < sigma n := by unfold sigma; positivity
  refine he.le.trans ((third_interior_of_hundred hn hs.le hg ⟨hv.1,by linarith [hv.2]⟩ hz').trans ?_)
  have hv' := pow_le_pow_left₀ hv.1 hv.2 3
  have hS : sigma n/n ≤ 0.01*sigma n := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith only [hS,hs,mul_le_mul_of_nonneg_left hv' hs.le,
    mul_le_mul_of_nonneg_right hv.2 (show 0 ≤ 0.006*(sigma n/n)+0.0054*sigma n by positivity)]

theorem third_D (hn : 256 ≤ n) : 0.15*sigma n ≤ D n (n-3) :=
  third_D_of_hundred (by omega)

theorem third_low (hn : 256 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    StationaryCap n (n-3) τ :=
  third_low_of_hundred (by omega) hl hu

theorem third_far (hn : 256 ≤ n) (hL : 2 ≤ L)
    (hf : JetClass n (sigma n) 0 L F) (hd : d ∈ Icc 0.44 (L/2))
    (hz : iteratedDeriv (n-3+1) F d = 0) :
    |iteratedDeriv (n-3) F d| ≤ sigma n/48 :=
  third_far_of_hundred (by omega) hL hf hd hz

#print axioms third_low_of_hundred
#print axioms third_far_of_hundred
#print axioms third_witness
end KiwiLean.R411.Terminal
