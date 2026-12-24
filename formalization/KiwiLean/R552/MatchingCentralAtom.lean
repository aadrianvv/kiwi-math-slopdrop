import KiwiLean.R552.MatchingCentralSlope
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

/-! # A uniform lower bound at an integer mean

Use the supporting line for the log-mass and compare its entropy to a
two-sided geometric law centered at the mean. This gives a uniform
constant without Fourier approximation or a delicate mode theorem.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

private theorem geometric_sum_bound {A : ℝ} (hA : 0 < A) (M : ℕ) :
    ∑ j ∈ Finset.range (M+1), (Real.exp (-1/A))^j ≤ 1+A := by
  let r := Real.exp (-1/A)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hA)
  have he := geom_sum_mul_neg r (M+1)
  have hP : 0 ≤ r^(M+1) := by positivity
  have HC : (1-r)*(1+A) ≥ 1 := by
    have H := Real.add_one_le_exp (1/A)
    have hExp : r*Real.exp (1/A) = 1 := by
      dsimp [r]
      rw [← Real.exp_add,show -1/A+1/A=0 by ring,Real.exp_zero]
    have H' := mul_le_mul_of_nonneg_left H hr0.le
    rw [hExp] at H'
    have hM : r*(1+A) ≤ A := calc
      _ = (r*(1/A+1))*A := by field_simp [hA.ne']
      _ ≤ 1*A := mul_le_mul_of_nonneg_right H' hA.le
      _ = _ := one_mul A
    nlinarith only [hM]
  change (∑ j ∈ Finset.range (M+1), r^j) ≤ 1+A
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hr1)
  rw [he]
  linarith only [hP,HC]

private theorem geometric_inj_sum {A : ℝ} (hA : 0 < A) {S : Finset ℕ} (f : ℕ → ℕ)
    (M : ℕ) (hinj : Set.InjOn f S) (hR : ∀ i ∈ S, f i ≤ M) :
    ∑ i ∈ S, (Real.exp (-1/A))^(f i) ≤ 1+A := by
  calc
    _ = ∑ j ∈ S.image f, (Real.exp (-1/A))^j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (M+1), (Real.exp (-1/A))^j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intro j hjh hj; positivity)
      intro w hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hR i hi))
    _ ≤ _ := geometric_sum_bound hA M

private theorem geometric_weight_sum {A : ℝ} (hA : 0 < A) {M k : ℕ} (hk : k ≤ M) :
    ∑ i ∈ Finset.range (M+1), Real.exp (-|(i:ℝ)-(k:ℝ)|/A) ≤ 2*(1+A) := by
  let S := Finset.range (M+1)
  let f (i : ℕ) := Real.exp (-|(i:ℝ)-(k:ℝ)|/A)
  have hL : ∑ i ∈ S.filter (·≤k), f i ≤ 1+A := by
    have HI : Set.InjOn (fun i : ℕ => k-i) (↑(S.filter (·≤k)) : Set ℕ) := by
      intro i hi j hj h
      have hI := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hJ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      change k-i=k-j at h
      omega
    calc
      _ = ∑ i ∈ S.filter (·≤k), (Real.exp (-1/A))^(k-i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hI := (Finset.mem_filter.mp hi).2
        have hI' : (i:ℝ) ≤ k := by exact_mod_cast hI
        simp only [f,abs_of_nonpos (sub_nonpos.mpr hI')]
        rw [← Real.exp_nat_mul,Nat.cast_sub hI]
        congr 1
        ring
      _ ≤ _ := geometric_inj_sum hA _ M HI (fun i hi => (Nat.sub_le _ _).trans hk)
  have hU : ∑ i ∈ S.filter (fun i => ¬ i≤k), f i ≤ 1+A := by
    have HI : Set.InjOn (fun i : ℕ => i-k) (↑(S.filter (fun i => ¬ i≤k)) : Set ℕ) := by
      intro i hi j hj h
      have hI := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hJ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      change i-k=j-k at h
      omega
    calc
      _ = ∑ i ∈ S.filter (fun i => ¬ i≤k), (Real.exp (-1/A))^(i-k) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hI := (Finset.mem_filter.mp hi).2
        have hK : k ≤ i := by omega
        have hI' : (k:ℝ) ≤ i := by exact_mod_cast hK
        simp only [f,abs_of_nonneg (sub_nonneg.mpr hI')]
        rw [← Real.exp_nat_mul,Nat.cast_sub hK]
        congr 1
        ring
      _ ≤ _ := geometric_inj_sum hA _ M HI (fun i hi => by
        have H := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        omega)
  change ∑ i ∈ S, f i ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (·≤k) f]
  linarith only [hL,hU]

/-- Comparison with an exponential weight, without an entropy API. -/
private theorem log_mass_ge_weight_log (S : Finset ℕ) (p w : ℕ → ℝ)
    (hp : ∀ i ∈ S, 0 < p i) (hw : ∀ i ∈ S, 0 < w i) (hS : S.Nonempty)
    (hMass : ∑ i ∈ S, p i = 1) :
    (∑ i ∈ S, p i*Real.log (w i)) - Real.log (∑ i ∈ S,w i) ≤
      ∑ i ∈ S, p i*Real.log (p i) := by
  let Z := ∑ i ∈ S,w i
  have hZ : 0 < Z := Finset.sum_pos hw hS
  have he (i : ℕ) (hi : i ∈ S) :
      p i*(Real.log (w i)-Real.log Z-Real.log (p i)) ≤ w i/Z-p i := by
    have h := Real.log_le_sub_one_of_pos (div_pos (div_pos (hw i hi) hZ) (hp i hi))
    rw [Real.log_div (div_ne_zero (hw i hi).ne' hZ.ne') (hp i hi).ne',
      Real.log_div (hw i hi).ne' hZ.ne'] at h
    convert mul_le_mul_of_nonneg_left h (hp i hi).le using 1
    field_simp [(hp i hi).ne']
  have H := Finset.sum_le_sum he
  rw [Finset.sum_sub_distrib,← Finset.sum_div,hMass,show ∑ i ∈ S, w i = Z from rfl,div_self hZ.ne',sub_self]
    at H
  have HT :
      ∑ i ∈ S, p i*(Real.log (w i)-Real.log Z-Real.log (p i)) =
        (∑ i ∈ S, p i*Real.log (w i)) -
          (∑ i ∈ S, p i)*Real.log Z - (∑ i ∈ S, p i*Real.log (p i)) := by
    simp only [Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by ring
  rw [HT,hMass,one_mul] at H
  linarith only [H]

theorem centralAtom_of_logConcave (p : ℕ → ℝ) {M k : ℕ}
    (hk : 0 < k) (hkM : k ≤ M) (hp : ∀ i ≤ M, 0 < p i)
    (hlc : ∀ i, i+2 ≤ M → p i * p (i+2) ≤ (p (i+1))^2)
    (hMass : ∑ i ∈ Finset.range (M+1), p i = 1)
    (hMean : ∑ i ∈ Finset.range (M+1), p i*(i:ℝ) = k)
    {V : ℝ} (hV : V = ∑ i ∈ Finset.range (M+1), p i*((i:ℝ)-k)^2) :
    Real.exp (-1)/(2*(2+Real.sqrt V)) ≤ p k := by
  let S := Finset.range (M+1)
  let D (i : ℕ) := |(i:ℝ)-(k:ℝ)|
  let Y := ∑ i ∈ S, p i*D i
  have hpS (i : ℕ) (hi : i ∈ S) : 0 < p i := hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hV0 : 0 ≤ V := by rw [hV]; exact Finset.sum_nonneg fun i hi => mul_nonneg (hpS i hi).le (sq_nonneg _)
  let A := 1+Real.sqrt V
  have hA : 0 < A := by dsimp [A]; positivity
  let w (i : ℕ) := Real.exp (-D i/A)
  let Z := ∑ i ∈ S, w i
  have hS : S.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) hS
  have hZU : Z ≤ 2*(1+A) := geometric_weight_sum hA hkM
  have hA₂ : V ≤ A^2 := by
    have H := Real.sq_sqrt hV0
    dsimp [A]
    nlinarith only [H,Real.sqrt_nonneg V]
  have hSquare : 0 ≤ ∑ i ∈ S, p i*(D i-A)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hpS i hi).le (sq_nonneg _)
  have hEq : ∑ i ∈ S, p i*(D i-A)^2 = V-2*A*Y+A^2 := calc
    _ = (∑ i ∈ S, p i*((i:ℝ)-k)^2)-2*A*(∑ i ∈ S, p i*D i)+A^2*(∑ i ∈ S,p i) := by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp [D]
      rw [← sq_abs ((i:ℝ)-k)]
      ring
    _ = _ := by rw [← hV,hMass,mul_one]
  rw [hEq] at hSquare
  have hYA : Y ≤ A := le_of_mul_le_mul_left (by nlinarith only [hSquare,hA₂]) (by positivity : 0 < 2*A)
  have hRel := log_mass_ge_weight_log S p w hpS (fun i _ => Real.exp_pos _) hS hMass
  have hc := central_log_le_weighted_sum p hk hkM hp hlc hMass hMean
  have hLog : -1-Real.log Z ≤ Real.log (p k) := calc
    _ ≤ (-Y/A)-Real.log Z := by
      apply sub_le_sub_right
      exact (le_div_iff₀ hA).mpr (by linarith only [hYA])
    _ = (∑ i ∈ S,p i*Real.log (w i))-Real.log Z := by
      simp only [w,Real.log_exp,Y]
      apply congrArg (· - Real.log Z)
      rw [← Finset.sum_neg_distrib,Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := hRel.trans hc
  have hb : Real.exp (-1)/Z ≤ p k := by
    apply (Real.log_le_log_iff (div_pos (Real.exp_pos _) hZ) (hp k hkM)).mp
    rwa [Real.log_div (Real.exp_ne_zero _) hZ.ne',Real.log_exp]
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hZ (show Z ≤ 2*(2+Real.sqrt V) by
    dsimp [A] at hZU; linarith only [hZU])).trans hb

#print axioms centralAtom_of_logConcave

end KiwiLean.R552
