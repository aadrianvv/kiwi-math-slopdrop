import EulerMobiusLog
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

theorem divisorSubsample_square_le (b : ℕ→ℂ) (N d : ℕ) (hd : 0<d) :
    ∑ n∈Finset.Icc 1 N, (if d∣n then ‖b (n/d)‖^2 else 0) ≤ ∑ n∈Finset.Icc 1 N, ‖b n‖^2 := by
  classical
  rw [←Finset.sum_filter]
  let T := (Finset.Icc 1 N).filter (d∣·)
  have he : Set.InjOn (·/d) ↑T := by
    intro x hx y hy h
    change x∈T at hx
    change y∈T at hy
    calc
      x = x/d*d := (Nat.div_mul_cancel (Finset.mem_filter.mp hx).2).symm
      _ = y/d*d := congrArg (·*d) h
      _ = y := Nat.div_mul_cancel (Finset.mem_filter.mp hy).2
  have H : T.image (·/d) ⊆ Finset.Icc 1 N := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hI,hD⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hn1 hD) hd,Nat.div_le_self _ _ |>.trans hnN⟩
  change (∑ n∈T, ‖b (n/d)‖^2) ≤ _
  rw [←Finset.sum_image (f:=fun a => ‖b a‖^2) he]
  exact Finset.sum_le_sum_of_subset_of_nonneg H (fun _ _ _ => sq_nonneg _)

theorem euler_log_finite_inverse (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (e : ArithmeticFunction ℤ) (b : ℕ→ℂ)
    (hb : ∀ n, b n=-(complexArithmetic e*reciprocalIndex) n)
    (n : ℕ) (hn : 0<n) (hnS : n.primeFactors⊆S) :
    -((e n):ℂ) = ∑ d ∈ (∏ p ∈ S,p).divisors,
      if d∣n then reciprocalMobius d*b (n/d) else 0 := by
  classical
  let P := ∏ p∈S,p
  have hP : 0<P := Finset.prod_pos fun p hp => (hS p hp).pos
  let D := P.divisors
  have H := congrFun (congrArg (fun f : ArithmeticFunction ℂ => (f : ℕ→ℂ))
    (euler_mobius_inverts_log e)) n
  change ((complexArithmetic e*reciprocalIndex)*reciprocalMobius) n = ((e n):ℂ) at H
  rw [mul_comm,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (f:=fun d q => reciprocalMobius d*(complexArithmetic e*reciprocalIndex) q)] at H
  have H' := congrArg (fun z : ℂ => -z) H
  rw [←Finset.sum_neg_distrib] at H'
  have hH : (∑ d∈n.divisors,reciprocalMobius d*b (n/d)) = -((e n):ℂ) := by
    refine (Finset.sum_congr rfl fun d _ => ?_).trans H'
    rw [hb,mul_neg]
  rw [←hH,←Finset.sum_filter]
  symm
  apply Finset.sum_subset (fun d hd => by
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hn.ne'⟩)
  intro d hd hD
  have hdn := (Nat.mem_divisors.mp hd).1
  have hdsq : ¬Squarefree d := by
    intro hsq
    have hrs : d.primeFactors⊆S := by
      intro p hp
      obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      exact hnS (hpr.mem_primeFactors (hpd.trans hdn) hn.ne')
    have hdp : d∣P := by
      rw [←Nat.prod_primeFactors_of_squarefree hsq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hrs
    exact hD (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdp,hP.ne'⟩,hdn⟩)
  rw [reciprocalMobius_eq_zero_of_not_squarefree hdsq,zero_mul]

/-- Passing back through Möbius inversion costs only the square of a fixed
finite divisor count, because the Euler coefficients are S-smooth. -/
theorem euler_log_square_le (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (e : ArithmeticFunction ℤ) (he : ∀ n, ¬n.primeFactors⊆S → e n=0)
    (b : ℕ→ℂ) (hb : ∀ n, b n=-(complexArithmetic e*reciprocalIndex) n)
    (N : ℕ) :
    ∑ n∈Finset.Icc 1 N, ‖((e n):ℂ)‖^2 ≤
      (((∏ p∈S,p).divisors.card:ℕ):ℝ)^2 * ∑ n∈Finset.Icc 1 N, ‖b n‖^2 := by
  classical
  let P := ∏ p∈S,p
  let D := P.divisors
  have hn (n : ℕ) (hn : n∈Finset.Icc 1 N) :
      ‖((e n):ℂ)‖^2 ≤ D.card * ∑ d∈D, if d∣n then ‖b (n/d)‖^2 else 0 := by
    by_cases hnS : n.primeFactors⊆S
    · let g (d : ℕ) := if d∣n then ‖b (n/d)‖ else 0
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
    · rw [he n hnS]
      simp only [Int.cast_zero,norm_zero,zero_pow (by decide : 2≠0)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => by split_ifs <;> positivity)
  have H := Finset.sum_le_sum hn
  refine H.trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun d hd =>
    divisorSubsample_square_le b N d (Nat.pos_of_mem_divisors hd)

#print axioms euler_log_square_le
end KiwiLean.P3a
