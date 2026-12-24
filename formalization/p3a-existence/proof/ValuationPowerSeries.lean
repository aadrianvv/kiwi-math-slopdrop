import EulerValuationSparsity
import Mathlib.RingTheory.MvPowerSeries.Basic
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

noncomputable def valuationMonomial (S : Finset ℕ) (n : ℕ) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (valuationVector S n)

@[simp] theorem valuationMonomial_apply (S : Finset ℕ) (n : ℕ) (p : S) :
    valuationMonomial S n p = valuationVector S n p := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (valuationVector S n)) p

noncomputable def eulerMvSeries (S : Finset ℕ) (e : ArithmeticFunction ℤ) : MvPowerSeries S ℤ :=
  fun v => e (valuationProduct S v)

noncomputable def weightMvPolynomial {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (w : ι→ℕ) : MvPolynomial S ℤ :=
  ∑ i, MvPolynomial.monomial (valuationMonomial S (w i)) 1

noncomputable def packetMvPolynomial (S : Finset ℕ) (E : Multiset (ℕ×ℤ)) : MvPolynomial S ℤ :=
  (E.map (fun a => MvPolynomial.monomial (valuationMonomial S a.1) a.2)).sum

theorem eulerPacketMvCoeff (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) (hES : ∀ a∈E,a.1.primeFactors⊆S)
    (v : S→₀ ℕ) :
    MvPowerSeries.coeff v (packetMvPolynomial S E : MvPowerSeries S ℤ) =
      eulerPacket E hE (valuationProduct S v) := by
  classical
  rw [eulerPacket_apply]
  let ev : MvPolynomial S ℤ →+ ℤ :=
    (MvPowerSeries.coeff (R:=ℤ) v).toAddMonoidHom.comp
      (MvPolynomial.coeToMvPowerSeries.ringHom (σ:=S) (R:=ℤ)).toAddMonoidHom
  change ev (packetMvPolynomial S E) = _
  rw [packetMvPolynomial,map_multiset_sum,Multiset.map_map]
  apply congrArg (fun T : Multiset ℤ => T.sum)
  apply Multiset.map_congr rfl
  intro a ha
  have he : valuationProduct S v=a.1 ↔ valuationMonomial S a.1=v := by
    constructor
    · intro he
      apply Finsupp.ext
      intro p
      rw [valuationMonomial_apply,←he,valuationProduct_vector_self S hS v]
    · intro he
      rw [←he]
      have h := valuationProduct_vector S (hE a ha).ne' (hES a ha)
      rw [show (valuationMonomial S a.1 : S→ℕ) = valuationVector S a.1 from funext (valuationMonomial_apply S a.1)]
      exact h
  change MvPowerSeries.coeff v ((MvPolynomial.monomial (valuationMonomial S a.1) a.2 :
    MvPolynomial S ℤ) : MvPowerSeries S ℤ) = _
  rw [MvPolynomial.coe_monomial,MvPowerSeries.coeff_monomial]
  by_cases hh : valuationProduct S v=a.1
  · rw [ite_eq_left hh,ite_eq_left (he.mp hh).symm]
  · rw [ite_eq_right hh,ite_eq_right (fun hs => hh (he.mpr hs.symm))]

/-- View the exact integral Euler recurrence as a multivariate formal
power-series identity with two specified integer polynomials. -/
theorem valuation_euler_ring_identity {ι : Type*} [Fintype ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (hW : ∀ i,(w i).primeFactors⊆S) (E : Multiset (ℕ×ℤ))
    (hE : ∀ a∈E,0<a.1) (hES : ∀ a∈E,a.1.primeFactors⊆S) (e : ArithmeticFunction ℤ)
    (he : (∑ i, divisorDelta (w i) (hw i).ne' 1) * e = eulerPacket E hE) :
    (weightMvPolynomial S w : MvPowerSeries S ℤ)*eulerMvSeries S e =
      (packetMvPolynomial S E : MvPowerSeries S ℤ) := by
  classical
  ext v
  rw [eulerPacketMvCoeff S hS E hE hES v]
  let F (i : ι) := MvPolynomial.monomial (valuationMonomial S (w i)) (1:ℤ)
  let f := MvPolynomial.coeToMvPowerSeries.ringHom (σ:=S) (R:=ℤ)
  change MvPowerSeries.coeff v (f (∑ i,F i)*eulerMvSeries S e) = _
  rw [map_sum,Finset.sum_mul,map_sum]
  have H := valuation_euler_recurrence w hw e _ he S hS hW (v : S→ℕ)
  refine (Finset.sum_congr rfl fun i _ => ?_).trans H
  change MvPowerSeries.coeff v ((F i : MvPowerSeries S ℤ)*eulerMvSeries S e) = _
  dsimp only [F]
  rw [MvPolynomial.coe_monomial,MvPowerSeries.coeff_monomial_mul,one_mul]
  have hh : valuationMonomial S (w i) ≤ v ↔ valuationVector S (w i) ≤ (v : S→ℕ) := by
    constructor <;> intro H p <;> simpa only [valuationMonomial_apply] using H p
  by_cases hp : valuationMonomial S (w i) ≤ v
  · rw [ite_eq_left hp,ite_eq_left (hh.mp hp)]
    change e (valuationProduct S (fun p => (v-valuationMonomial S (w i)) p)) = _
    simp only [Finsupp.tsub_apply,valuationMonomial_apply]
    rfl
  · rw [ite_eq_right hp,ite_eq_right (fun h => hp (hh.mpr h))]

#print axioms valuation_euler_ring_identity
end KiwiLean.P3a
