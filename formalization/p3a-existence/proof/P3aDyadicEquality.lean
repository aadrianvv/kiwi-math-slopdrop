import P3aDyadicSelectActual
import P3aOnsetUniqueness

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
open KiwiLean.FlagshipP3aOnset

theorem dyadic_eq_numerator {Q U R : ℤ[X]} {D : Multiset ℕ} {M : ℕ}
    (hQ : Q≠0) (hQU : Q=(∏ i, U.comp (Polynomial.X^(dyadicWeights i)))*R)
    (hU : U.coeff 0=1) (hD : ∀ j∈D,1<j) (hR : R=(D.map (fun j => cyclotomic j ℤ)).prod)
    (hE : Q.natDegree=cost (profileList M (fun t => D.count (2^(t+1))))) :
    Q=((↑(profileList M (fun t => D.count (2^(t+1)))) : Multiset ℕ).map
      (fun t => cyclotomic (2^(t+1)) ℤ)).prod := by
  let V := ∏ i, U.comp (Polynomial.X^(dyadicWeights i))
  have hv : V≠0 := left_ne_zero_of_mul (hQU ▸ hQ)
  have hr : R≠0 := right_ne_zero_of_mul (hQU ▸ hQ)
  have hdeg := congrArg natDegree hQU
  change Q.natDegree=(V*R).natDegree at hdeg
  rw [natDegree_mul hv hr] at hdeg
  have hc := dyadic_cost_le_degree D M R hD hR
  have hvdeg : V.natDegree=0 := by omega
  have hdvd : U ∣ V := by
    let i : ↥dyadicExponents := ⟨0,by decide⟩
    have H := Finset.dvd_prod_of_mem (fun j => U.comp (Polynomial.X^(dyadicWeights j)))
      (Finset.mem_univ i)
    simpa [i,dyadicWeights,V] using H
  have hUd := natDegree_le_of_dvd hdvd hv
  rw [hvdeg] at hUd
  have hU1 := eq_C_of_natDegree_le_zero hUd
  rw [hU, map_one] at hU1
  have hQR : Q=R := by simpa [hU1] using hQU
  let E := dyadicSuborders D M
  have he : E≤D := dyadicSuborders_le D M
  have hd : R.natDegree=(D.map Nat.totient).sum := by
    rw [hR,natDegree_multiset_prod_of_monic]
    · simp [Multiset.map_map,natDegree_cyclotomic]
    · intro P hP
      obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hP
      exact cyclotomic.monic (by have := hD j hj; omega) ℤ
  have hs : (E.map Nat.totient).sum = (D.map Nat.totient).sum := by
    rw [show (E.map Nat.totient).sum = _ from dyadicSuborders_sum D M,←hd,←hE,hQR]
  have hED : E=D := by
    obtain ⟨T,hT⟩ := Multiset.le_iff_exists_add.mp he
    have hzero : (T.map Nat.totient).sum=0 := by
      conv_rhs at hs => rw [hT]
      rw [Multiset.map_add,Multiset.sum_add] at hs
      omega
    by_contra hne
    have ht : T≠0 := by intro h; rw [h,add_zero] at hT; exact hne hT.symm
    obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero ht
    have hDj : j∈D := by rw [hT,Multiset.mem_add]; exact Or.inr hj
    have hp : 0<j.totient := Nat.totient_pos.mpr (by have := hD j hDj; omega)
    have hmp : j.totient∈T.map Nat.totient := Multiset.mem_map.mpr ⟨j,hj,rfl⟩
    obtain ⟨S,hS⟩ := Multiset.le_iff_exists_add.mp (Multiset.singleton_le.mpr hmp)
    rw [hS,Multiset.sum_add,Multiset.sum_singleton] at hzero
    omega
  conv_lhs => rw [hQR,hR,←hED,show E=dyadicSuborders D M from rfl,
    dyadicSuborders,Multiset.map_map]
  rw [profileList,Multiset.sort_eq]
  rfl

#print axioms dyadic_eq_numerator
end KiwiLean.P3a
