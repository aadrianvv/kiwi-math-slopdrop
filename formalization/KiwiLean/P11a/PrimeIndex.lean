import Mathlib.Data.Nat.Factors

/-! No overcounting in the two explicit interval-divisor witness families. -/

namespace KiwiLean.P11a

/-- A sorted list of natural primes is recovered from its product. -/
theorem eq_sorted_primes_of_prod_eq {l m : List ℕ}
    (hl : l.SortedLE) (hm : m.SortedLE)
    (pl : ∀ p ∈ l, Nat.Prime p) (pm : ∀ p ∈ m, Nat.Prime p)
    (h : l.prod = m.prod) : l = m :=
  List.Perm.eq_of_sortedLE hl hm
    ((Nat.primeFactorsList_unique h pl).trans
      (Nat.primeFactorsList_unique rfl pm).symm)

/-- In the first family, the larger prime and then the smaller prime are unique. -/
theorem firstEndpoint_injective
    {p p' P P' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hP : P.Prime) (hP' : P'.Prime) (h₁ : p ≤ P) (h₂ : p' ≤ P')
    (h : 2^10 * p * P = 2^10 * p' * P') : p = p' ∧ P = P' := by
  have he : p * P = p' * P' := by
    simp only [mul_assoc] at h
    exact Nat.mul_left_cancel (by decide : 0 < 2 ^ 10) h
  have he' : [p,P] = [p',P'] := eq_sorted_primes_of_prod_eq
    (by simp [List.sortedLE_iff_pairwise, h₁]) (by simp [List.sortedLE_iff_pairwise, h₂])
    (by simp [hp,hP]) (by simp [hp',hP']) (by simpa using he)
  simpa using he'

/-- The five primes at the large endpoint are unique, in their prescribed order. -/
theorem secondEndpoint_injective
    {a b u v P a' b' u' v' P' : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hu : u.Prime) (hv : v.Prime) (hP : P.Prime)
    (ha' : a'.Prime) (hb' : b'.Prime) (hu' : u'.Prime) (hv' : v'.Prime) (hP' : P'.Prime)
    (h₁ : a ≤ b ∧ b ≤ u ∧ u ≤ v ∧ v ≤ P)
    (h₂ : a' ≤ b' ∧ b' ≤ u' ∧ u' ≤ v' ∧ v' ≤ P')
    (h : a*b*(u*v)*P = a'*b'*(u'*v')*P') :
    a = a' ∧ b = b' ∧ u = u' ∧ v = v' ∧ P = P' := by
  have hs₁ : [a,b,u,v,P].SortedLE := by
    simp [List.sortedLE_iff_pairwise]
    omega
  have hs₂ : [a',b',u',v',P'].SortedLE := by
    simp [List.sortedLE_iff_pairwise]
    omega
  have he : [a,b,u,v,P] = [a',b',u',v',P'] := eq_sorted_primes_of_prod_eq hs₁ hs₂
    (by simp [ha,hb,hu,hv,hP]) (by simp [ha',hb',hu',hv',hP'])
    (by simpa [mul_assoc] using h)
  simpa using he

#print axioms firstEndpoint_injective
#print axioms secondEndpoint_injective

end KiwiLean.P11a
