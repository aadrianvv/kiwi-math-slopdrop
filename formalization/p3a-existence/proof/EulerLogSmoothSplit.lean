import EulerLogSupportBound

namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem product_prime_power_support_subset (n : ℕ) (T : Finset ℕ)
    (hT : ∀ p∈T,p.Prime) :
    (∏ p∈T,p^(n.factorization p)).primeFactors⊆T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp,Nat.primeFactors_mul (pow_ne_zero _ (hT p (by simp)).ne_zero)
      (Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hT q (Finset.mem_insert_of_mem hq)).ne_zero))]
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · have hpp := hT p (by simp)
      cases hN : n.factorization p with
      | zero => simp [hN] at h
      | succ k =>
        rw [hN,Nat.primeFactors_pow_succ,hpp.primeFactors,Finset.mem_singleton] at h
        exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (ih (fun q hq => hT q (Finset.mem_insert_of_mem hq)) h)

theorem signed_smooth_split_exists (n : ℕ) (hn : n≠0) (S : Finset ℕ) :
    ∃ a b : ℕ, a≠0 ∧ b≠0 ∧ n=a*b ∧ a.primeFactors⊆S ∧ Disjoint b.primeFactors S := by
  classical
  let T := n.primeFactors.filter (fun p => p∈S)
  let W := n.primeFactors.filter (fun p => p∉S)
  let a := ∏ p∈T,p^(n.factorization p)
  let b := ∏ p∈W,p^(n.factorization p)
  have ht (p : ℕ) (hp : p∈T) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hw (p : ℕ) (hp : p∈W) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  refine ⟨a,b,Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (ht p hp).ne_zero),
    Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hw p hp).ne_zero),?_,?_,?_⟩
  · rw [Nat.prod_primeFactors_pow_factorization hn,←Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p∈S) (fun p => p^(n.factorization p))]
  · intro p hp
    exact (Finset.mem_filter.mp (product_prime_power_support_subset n T ht hp)).2
  · apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (Finset.mem_filter.mp (product_prime_power_support_subset n W hw hp)).2 hp'

theorem eulerLog_divisor_formula (e : ArithmeticFunction ℤ) (n : ℕ) :
    - (complexArithmetic e*reciprocalIndex) n =
      -∑ d∈n.divisors,(e d:ℂ)/((n/d:ℕ):ℂ) := by
  classical
  rw [ArithmeticFunction.mul_apply]
  congr 1
  apply Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩,
      (Nat.mem_divisorsAntidiagonal.mp hp).2⟩
  · intro p hp q hq he
    have H := Nat.mem_divisorsAntidiagonal.mp hp
    have H' := Nat.mem_divisorsAntidiagonal.mp hq
    have hn : p.1≠0 := by intro h; exact H.2 (by rw [←H.1,h,zero_mul])
    refine Prod.ext he ?_
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    rw [H.1,he,H'.1]
  · intro d hd
    have H := Nat.mem_divisors.mp hd
    exact ⟨(d,n/d),Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' H.1,H.2⟩,rfl⟩
  · intro p hp
    have H := Nat.mem_divisorsAntidiagonal.mp hp
    have hn : p.1≠0 := by intro h; exact H.2 (by rw [←H.1,h,zero_mul])
    have he : n/p.1=p.2 := by rw [←H.1,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]
    rw [he]
    rw [complexArithmetic_apply]
    rfl

theorem euler_log_smooth_times_rough (e : ArithmeticFunction ℤ) (S : Finset ℕ)
    (hE : ∀ n,¬n.primeFactors⊆S → e n=0)
    (a m : ℕ) (ha : a≠0) (hm : m≠0) (hS : Disjoint m.primeFactors S) :
    - (complexArithmetic e*reciprocalIndex) (a*m) =
      (-(complexArithmetic e*reciprocalIndex) a)/(m:ℂ) := by
  classical
  rw [eulerLog_divisor_formula,eulerLog_divisor_formula,neg_div]
  congr 1
  conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
  have hsub : a.divisors⊆(a*m).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans (dvd_mul_right _ _),mul_ne_zero ha hm⟩
  rw [←Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro d hd
    have H := (Nat.mem_divisors.mp hd).1
    rw [mul_comm a m,Nat.mul_div_assoc m H,Nat.cast_mul]
    conv_rhs => rw [←div_eq_mul_inv,div_div]
    exact congrArg (fun x : ℂ => (e d:ℂ) / x) (mul_comm _ _)
  · intro d hd hd'
    have hD := Nat.mem_divisors.mp hd
    have hd0 : d≠0 := fun h => hD.2 (zero_dvd_iff.mp (by simpa only [h] using hD.1))
    have h0 : ¬d.primeFactors⊆S := by
      intro hp
      have HC : Nat.Coprime d m := (Nat.disjoint_primeFactors hd0 hm).mp
        ((Finset.disjoint_of_subset_left hp hS.symm))
      exact hd' (Nat.mem_divisors.mpr ⟨HC.dvd_of_dvd_mul_right hD.1,ha⟩)
    simp [hE d h0]

#print axioms euler_log_smooth_times_rough
end KiwiLean.P3a
