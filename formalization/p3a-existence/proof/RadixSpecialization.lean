import MinimalVanishingBlock
import StableIntegerPolynomial
namespace KiwiLean.P3a
open scoped BigOperators

def radixExponent (n B : ℕ) (v : Fin n→ℕ) : ℕ := ∑ i,v i*B^i.val

theorem radixExponent_succ (n B : ℕ) (v : Fin (n+1)→ℕ) :
    radixExponent (n+1) B v = v 0 + B*radixExponent n B (fun i => v i.succ) := by
  rw [radixExponent,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,radixExponent]
  congr 1
  rw [mul_comm B,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radixExponent_injective_bounded (n B : ℕ) (hB : 0<B)
    (v w : Fin n→ℕ) (hv : ∀ i,v i<B) (hw : ∀ i,w i<B)
    (h : radixExponent n B v = radixExponent n B w) : v=w := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [radixExponent_succ,radixExponent_succ] at h
    have H := congrArg (· % B) h
    have Hm (a b : ℕ) : (a+B*b)%B=a%B := by
      rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero, Nat.mod_mod]
    rw [Hm,Hm,Nat.mod_eq_of_lt (hv 0),Nat.mod_eq_of_lt (hw 0)] at H
    rw [H] at h
    have ht := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have htail := ih _ _ (fun i => hv i.succ) (fun i => hw i.succ) ht
    funext i
    exact i.cases H (congrFun htail)

noncomputable def radixPolynomial {K : Type*} [CommRing K] (n B : ℕ)
    (P : MvPolynomial (Fin n) K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.X ^ (B^i.val)) P

theorem radixPolynomial_monomial {K : Type*} [CommRing K] (n B : ℕ)
    (v : Fin n→₀ℕ) (c : K) :
    radixPolynomial n B (MvPolynomial.monomial v c) =
      Polynomial.monomial (radixExponent n B v) c := by
  classical
  rw [radixPolynomial,MvPolynomial.eval₂_monomial,
    Finsupp.prod_of_support_subset (s:=Finset.univ) v (Finset.subset_univ _) _
      (fun _ _ => pow_zero _)]
  simp_rw [←pow_mul,Finset.prod_pow_eq_pow_sum,radixExponent,mul_comm (B^_)]
  rw [Polynomial.C_mul_X_pow_eq_monomial]

theorem radixPolynomial_coefficient {K : Type*} [CommRing K] (n B : ℕ) (hB : 0<B)
    (P : MvPolynomial (Fin n) K) (hV : ∀ v∈P.support,∀ i,v i<B)
    (a : Fin n→₀ℕ) (ha : a∈P.support) :
    (radixPolynomial n B P).coeff (radixExponent n B a)=P.coeff a := by
  classical
  let f := MvPolynomial.eval₂Hom (R:=K) Polynomial.C
    (fun i : Fin n => Polynomial.X ^ (B^i.val))
  have H := congrArg f P.as_sum
  rw [map_sum] at H
  change radixPolynomial n B P = ∑ v∈P.support,radixPolynomial n B (MvPolynomial.monomial v (P.coeff v)) at H
  rw [H,Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
  · rw [radixPolynomial_monomial,Polynomial.coeff_monomial]
    simp
  · intro v hv hne
    rw [radixPolynomial_monomial,Polynomial.coeff_monomial]
    have hne' : radixExponent n B v ≠ radixExponent n B a := by
      intro he
      apply hne
      apply Finsupp.ext
      exact congrFun (radixExponent_injective_bounded n B hB v a (hV v hv) (hV a ha) he)
    simp [hne']
  · exact fun h => (h ha).elim

/-- There is a common positive monomial specialization that keeps every
one of finitely many nonzero certificate polynomials nonzero. -/
theorem finite_certificate_radix_nonzero {K I : Type*} [CommRing K] (n : ℕ)
    (T : Finset I) (P : I→MvPolynomial (Fin n) K) (hP : ∀ i∈T,P i≠0) :
    ∃ B : ℕ, 0<B ∧ ∀ i∈T,radixPolynomial n B (P i)≠0 := by
  classical
  let S := T.biUnion (fun i => (P i).support)
  let B := 1+∑ v∈S,∑ j : Fin n,v j
  have hB : 0<B := by dsimp [B]; omega
  have hV (i : I) (hi : i∈T) (v : Fin n→₀ℕ) (hv : v∈(P i).support) (j : Fin n) : v j<B := by
    have H₁ : v j≤∑ u : Fin n,v u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have H₂ : (∑ u : Fin n,v u) ≤ ∑ u∈S,∑ j : Fin n,u j :=
      Finset.single_le_sum (f:=fun u : Fin n→₀ℕ => ∑ j : Fin n,u j) (fun _ _ => Nat.zero_le _) (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
    dsimp [B]
    omega
  refine ⟨B,hB,?_⟩
  intro i hi he
  obtain ⟨a,ha⟩ := MvPolynomial.exists_coeff_ne_zero (hP i hi)
  have hA := radixPolynomial_coefficient n B hB (P i) (hV i hi) a (MvPolynomial.mem_support_iff.mpr ha)
  rw [he,Polynomial.coeff_zero] at hA
  exact ha hA.symm

theorem finite_certificate_radix_above {K I : Type*} [CommRing K] (n L : ℕ)
    (T : Finset I) (P : I→MvPolynomial (Fin n) K) (hP : ∀ i∈T,P i≠0) :
    ∃ B : ℕ, L<B ∧ ∀ i∈T,radixPolynomial n B (P i)≠0 := by
  classical
  let S := T.biUnion (fun i => (P i).support)
  let B := L+1+∑ v∈S,∑ j : Fin n,v j
  have hB' : L<B := by dsimp [B]; omega
  have hB : 0<B := by omega
  have hV (i : I) (hi : i∈T) (v : Fin n→₀ℕ) (hv : v∈(P i).support) (j : Fin n) : v j<B := by
    have H₁ : v j≤∑ u : Fin n,v u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have H₂ : (∑ u : Fin n,v u) ≤ ∑ u∈S,∑ j : Fin n,u j :=
      Finset.single_le_sum (f:=fun u : Fin n→₀ℕ => ∑ j : Fin n,u j) (fun _ _ => Nat.zero_le _) (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
    dsimp [B]
    omega
  refine ⟨B,hB',?_⟩
  intro i hi he
  obtain ⟨a,ha⟩ := MvPolynomial.exists_coeff_ne_zero (hP i hi)
  have hA := radixPolynomial_coefficient n B hB (P i) (hV i hi) a (MvPolynomial.mem_support_iff.mpr ha)
  rw [he,Polynomial.coeff_zero] at hA
  exact ha hA.symm

#print axioms finite_certificate_radix_nonzero
#print axioms radixPolynomial_coefficient
#print axioms radixExponent_injective_bounded
end KiwiLean.P3a
