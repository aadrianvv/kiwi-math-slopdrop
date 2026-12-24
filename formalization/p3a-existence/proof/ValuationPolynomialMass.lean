import ValuationPowerSeries
namespace KiwiLean.P3a
open scoped BigOperators

theorem packetMvPolynomial_eval_one (S : Finset ℕ) (E : Multiset (ℕ×ℤ)) :
    MvPolynomial.eval (fun _ : S => (1:ℤ)) (packetMvPolynomial S E) = (E.map Prod.snd).sum := by
  let f := MvPolynomial.eval (fun _ : S => (1:ℤ))
  change f (packetMvPolynomial S E) = _
  rw [packetMvPolynomial,map_multiset_sum,Multiset.map_map]
  apply congrArg (fun T : Multiset ℤ => T.sum)
  apply Multiset.map_congr rfl
  intro a _
  change MvPolynomial.eval (fun _ : S => (1:ℤ))
    (MvPolynomial.monomial (valuationMonomial S a.1) a.2) = a.2
  simp [MvPolynomial.eval_monomial,Finsupp.prod]

theorem weightMvPolynomial_eval_one {ι : Type*} [Fintype ι] (S : Finset ℕ) (w : ι→ℕ) :
    MvPolynomial.eval (fun _ : S => (1:ℤ)) (weightMvPolynomial S w) = (Fintype.card ι:ℤ) := by
  rw [weightMvPolynomial,map_sum]
  simp [MvPolynomial.eval_monomial,Finsupp.prod]

theorem packetMvPolynomial_dvd_eval_one_unit (S : Finset ℕ) (E : Multiset (ℕ×ℤ))
    (he : (E.map Prod.snd).sum = -1) (V : MvPolynomial S ℤ) (hV : V ∣ packetMvPolynomial S E) :
    IsUnit (MvPolynomial.eval (fun _ : S => (1:ℤ)) V) := by
  have H := map_dvd (MvPolynomial.eval (fun _ : S => (1:ℤ))) hV
  rw [packetMvPolynomial_eval_one,he] at H
  exact isUnit_of_dvd_unit H (isUnit_one.neg)

#print axioms packetMvPolynomial_dvd_eval_one_unit
end KiwiLean.P3a
