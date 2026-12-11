import KiwiLean.FeigenbaumLimit.Wave11FPerronHigh
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KiwiLean.Wave11F
noncomputable section

theorem potential_early_bound {y d : ℝ} (hy : 4≤y) (hd : 1≤d) (hd' : d≤2) :
    |potential y-potential (y-2*d^2/y)-4|≤200 := by
  have H : 0<y := by linarith
  let u := 1/y
  have hu : 0≤u := by dsimp [u]; positivity
  have hu' : u≤1/4 := one_div_le_one_div_of_le (by norm_num) hy
  have HD : d^2≤4 := by nlinarith [mul_nonneg (show 0≤2-d by linarith) (show 0≤2+d by linarith)]
  have HU : u^2≤1 := by nlinarith [mul_nonneg (show 0≤1-u by linarith) (show 0≤1+u by linarith)]
  have HF : d^4≤16 := by nlinarith [mul_nonneg (show 0≤4-d^2 by linarith) (show 0≤4+d^2 by positivity)]
  have H₁ : 0≤u*d^2 := by positivity
  have H₂ : u*d^2≤4 := by nlinarith [mul_le_mul (show u≤1 by linarith) HD (show 0≤d^2 by positivity) (show (0:ℝ)≤1 by norm_num)]
  have H₃ : 0≤u^2*d^4 := by positivity
  have H₄ : u^2*d^4≤16 := by nlinarith [mul_le_mul HU HF (show 0≤d^4 by positivity) (show (0:ℝ)≤1 by norm_num)]
  rw [potential_difference H.ne',abs_le]
  change -(200:ℝ)≤localD u d-4 ∧ localD u d-4≤200
  unfold localD
  constructor <;> nlinarith [sq_nonneg d]

theorem potential_telescopes {n T : ℕ} (x : ℝ) (hp : ∀ i<n,0<py x i)
    (hT : T<n) (hh : ∀ j<T,4≤py x j) (k : ℕ) (hk : k≤T) :
    |potential x-potential (py x k)-4*(k:ℝ)|≤
      200*((min k 2:ℕ):ℝ)+50000*(1/py x k-1/x) := by
  induction k with
  | zero =>
    simp [py,KiwiLean.Feigenbaum.state]
  | succ k ih =>
    have Hk : k<T := by omega
    have Hn : k<n := by omega
    have Hnext := hp (k+1) (by omega)
    have Hrec := reciprocal_step_lower x hp k Hn Hnext
    have HI := ih (by omega)
    have E : potential x-potential (py x (k+1))-4*(↑(k+1):ℝ) =
      (potential x-potential (py x k)-4*(k:ℝ))+(potential (py x k)-potential (py x (k+1))-4) := by
      push_cast
      ring
    rw [E]
    refine (abs_add_le ..).trans ?_
    by_cases h : k<2
    · have hD₁ := pd_at_least_one x hp (show k≤n by omega)
      have hD₂ := pd_small_before x hp k (by omega) (fun i hi => hh i (by omega))
      have H := potential_early_bound (hh k Hk) hD₁ hD₂
      rw [←py_succ x k] at H
      have hM : ((min (k+1) 2:ℕ):ℝ)=((min k 2:ℕ):ℝ)+1 := by
        rw [min_eq_left (show k+1≤2 by omega),min_eq_left h.le,Nat.cast_succ]
      nlinarith [show 0≤(1/py x k)^3 by exact pow_nonneg (div_nonneg (by norm_num) (hp k Hn).le) 3]
    · have H := local_potential_error x hp (k-2) (by omega) (fun i hi => hh i (by omega))
      have Hidx : k-2+2=k := by omega
      have Hidx' : k-2+3=k+1 := by omega
      rw [Hidx,Hidx'] at H
      have hM : min (k+1) 2=min k 2 := by omega
      rw [hM]
      linarith

theorem potential_topEigen_bound (n : ℕ) (hn : 34≤n) :
    |potential (topEigen n)-4*(n:ℝ)|≤26000 := by
  let x := topEigen n
  have hp : ∀ i<n,0<py x i := (topEigen_positive_pivots n).1
  obtain ⟨T,_,hT,hlo,hhi,hh,hTail⟩ := threshold_exists (n:=n) hn
  change 2≤py x T at hlo
  change py x T<4 at hhi
  have HT := potential_telescopes x hp hT hh T le_rfl
  have hMin : ((min T 2:ℕ):ℝ)≤2 := by exact_mod_cast Nat.min_le_right T 2
  have Hrec : 1/py x T≤1/2 := one_div_le_one_div_of_le (by norm_num) hlo
  have hx : 0<x := by have H := topEigen_gt_eight n hn; change 8<x at H; linarith
  have Hinv : 0≤1/x := by positivity
  have Hpt : |potential (py x T)|≤16 := by
    unfold potential
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (show 0≤4-py x T by linarith) (show 0≤py x T by linarith)]
  have HTail : |(n:ℝ)-(T:ℝ)|≤9 := by
    have H : n≤T+9 := by omega
    have H' : (n:ℝ)≤(T:ℝ)+9 := by exact_mod_cast H
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hT.le))]
    linarith
  have E : potential x-4*(n:ℝ)=(potential x-potential (py x T)-4*(T:ℝ))+
      potential (py x T)-4*((n:ℝ)-(T:ℝ)) := by ring
  change |potential x-4*(n:ℝ)|≤26000
  rw [E,sub_eq_add_neg]
  refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
  rw [abs_neg,abs_mul,show |(4:ℝ)|=4 by norm_num]
  linarith

theorem topEigen_sharp_rate (n : ℕ) (hn : 34≤n) :
    |topEigen n-(2*Real.sqrt n+2)|≤26004/Real.sqrt n := by
  let x := topEigen n
  let s := Real.sqrt (n:ℝ)
  have hs : 0<s := by unfold s; exact Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hsSq : s^2=(n:ℝ) := by unfold s; exact Real.sq_sqrt (by positivity)
  have hX : 8<x := topEigen_gt_eight n hn
  have hC := potential_topEigen_bound n hn
  have H : |x-(2*s+2)| *(x-2+2*s)≤26004 := by
    have HE : (x-(2*s+2))*(x-2+2*s)=potential x-4*(n:ℝ)+4 := by unfold potential; nlinarith
    rw [←abs_of_nonneg (show 0≤x-2+2*s by linarith),←abs_mul,HE]
    exact (abs_add_le ..).trans (by have HC : |potential x-4*(n:ℝ)|≤26000 := hC; linarith [show |(4:ℝ)|=4 by norm_num])
  exact (le_div_iff₀ hs).mpr ((mul_le_mul_of_nonneg_left (show s≤x-2+2*s by linarith) (abs_nonneg _)).trans H)

#print axioms topEigen_sharp_rate
end
end KiwiLean.Wave11F
