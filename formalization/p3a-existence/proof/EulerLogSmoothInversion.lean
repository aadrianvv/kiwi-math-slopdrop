import EulerLogSupportBound

namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem smooth_divisorSubsample_square_le (S : Finset ℕ) (b : ℕ→ℂ) (N d : ℕ) (hd : 0<d) :
    ∑ n∈(Finset.Icc 1 N).filter (fun n => n.primeFactors⊆S), (if d∣n then ‖b (n/d)‖^2 else 0) ≤ ∑ n∈(Finset.Icc 1 N).filter (fun n => n.primeFactors⊆S), ‖b n‖^2 := by
  classical
  rw [←Finset.sum_filter]
  let U := (Finset.Icc 1 N).filter (fun n => n.primeFactors⊆S)
  let T := U.filter (d∣·)
  have he : Set.InjOn (·/d) ↑T := by
    intro x hx y hy h
    change x∈T at hx
    change y∈T at hy
    calc
      x = x/d*d := (Nat.div_mul_cancel (Finset.mem_filter.mp hx).2).symm
      _ = y/d*d := congrArg (·*d) h
      _ = y := Nat.div_mul_cancel (Finset.mem_filter.mp hy).2
  have H : T.image (·/d) ⊆ U := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hI,hD⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI,hS⟩ := Finset.mem_filter.mp hI
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hn1 hD) hd,Nat.div_le_self _ _ |>.trans hnN⟩,
      (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hD) (Nat.ne_of_gt hn1)).trans hS⟩
  change (∑ n∈T, ‖b (n/d)‖^2) ≤ _
  rw [←Finset.sum_image (f:=fun a => ‖b a‖^2) he]
  exact Finset.sum_le_sum_of_subset_of_nonneg H (fun _ _ _ => sq_nonneg _)
theorem smooth_euler_log_square_le (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (e : ArithmeticFunction ℤ)
    (b : ℕ→ℂ) (hb : ∀ n, b n=-(complexArithmetic e*reciprocalIndex) n)
    (N : ℕ) :
    ∑ n∈(Finset.Icc 1 N).filter (fun n => n.primeFactors⊆S), ‖((e n):ℂ)‖^2 ≤
      (((∏ p∈S,p).divisors.card:ℕ):ℝ)^2 * ∑ n∈(Finset.Icc 1 N).filter (fun n => n.primeFactors⊆S), ‖b n‖^2 := by
  classical
  let P := ∏ p∈S,p
  let D := P.divisors
  let U := (Finset.Icc 1 N).filter (fun n => n.primeFactors⊆S)
  have hn (n : ℕ) (hn : n∈U) :
      ‖((e n):ℂ)‖^2 ≤ D.card * ∑ d∈D, if d∣n then ‖b (n/d)‖^2 else 0 := by
    obtain ⟨hn,hnS⟩ := Finset.mem_filter.mp hn
    let g (d : ℕ) := if d∣n then ‖b (n/d)‖ else 0
    have hg (d : ℕ) : ‖(if d∣n then reciprocalMobius d*b (n/d) else 0)‖≤g d := by
      dsimp [g]
      split_ifs
      · rw [norm_mul]
        calc
          _ ≤ 1*‖b (n/d)‖ := mul_le_mul_of_nonneg_right (reciprocalMobius_norm d) (norm_nonneg (b (n/d)))
          _ = _ := one_mul _
      · simp
    have H := euler_log_finite_inverse S hS e b hb n (Finset.mem_Icc.mp hn).1 hnS
    have H' : ‖((e n):ℂ)‖ ≤ ∑ d∈D,g d := by
      rw [←norm_neg,H]
      exact (norm_sum_le D (fun d => if d∣n then reciprocalMobius d*b (n/d) else 0)).trans
        (Finset.sum_le_sum fun d _ => hg d)
    apply (pow_le_pow_left₀ (norm_nonneg _) H' _).trans
    have hh := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) g
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    refine hh.trans_eq ?_
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    simp only [g]
    split_ifs <;> simp
  have H := Finset.sum_le_sum hn
  refine H.trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun d hd =>
    smooth_divisorSubsample_square_le S b N d (Nat.pos_of_mem_divisors hd)

#print axioms smooth_euler_log_square_le
end KiwiLean.P3a
