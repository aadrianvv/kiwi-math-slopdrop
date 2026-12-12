import ValuationPowerSeries

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def polynomialOrthantTail {σ : Type*} (x : σ→ℕ) : MvPolynomial σ ℤ →+ ℤ :=
  (Finsupp.liftAddHom (fun a : σ→₀ℕ =>
    if x≤(⇑a) then AddMonoidHom.id ℤ else 0)).comp
      (AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

theorem polynomialOrthantTail_monomial {σ : Type*} (x : σ→ℕ) (a : σ→₀ℕ) (c : ℤ) :
    polynomialOrthantTail x (MvPolynomial.monomial a c) = if x≤(⇑a) then c else 0 := by
  classical
  unfold polynomialOrthantTail
  change (Finsupp.single a c).sum (fun b t => (if x≤(⇑b) then AddMonoidHom.id ℤ else 0) t) = _
  rw [Finsupp.sum_single_index (by simp)]
  by_cases h : x≤(⇑a) <;> simp [h]

theorem polynomialOrthantTail_packet (S : Finset ℕ) (E : Multiset (ℕ×ℤ)) (x : S→ℕ) :
    polynomialOrthantTail x (packetMvPolynomial S E) =
      (E.map (fun a => if x≤valuationVector S a.1 then a.2 else 0)).sum := by
  classical
  induction E using Multiset.induction_on with
  | empty => simp [packetMvPolynomial]
  | cons a E ih =>
    simp only [packetMvPolynomial,Multiset.map_cons,Multiset.sum_cons,map_add,
      polynomialOrthantTail_monomial]
    rw [show (polynomialOrthantTail x) (E.map (fun a => MvPolynomial.monomial
      (valuationMonomial S a.1) a.2)).sum = _ from ih]
    congr 1
    have he : (⇑(valuationMonomial S a.1))=valuationVector S a.1 := by ext i; simp
    rw [he]
    congr 1

#print axioms polynomialOrthantTail_packet
end KiwiLean.P3a
