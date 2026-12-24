import StablePrimeBinomialAxis

namespace KiwiLean.P3a
open MvPolynomial

theorem stable_prime_divides_binomial {σ : Type*} [Fintype σ]
    (V : MvPolynomial σ ℤ) (hp : Prime V)
    (hc : IsUnit (constantCoeff V))
    (hV : ∀ z : σ→ℂ, (∀ i,‖z i‖<1) → eval₂ (algebraMap ℤ ℂ) z V≠0) :
    ∃ a b : σ→₀ℕ, a≠b ∧
      V ∣ (monomial a 1 - monomial b 1 : MvPolynomial σ ℤ) := by
  classical
  have H : ∃ a∈V.support, a≠0 := by
    by_contra! h
    have H : V = C (constantCoeff V) := by
      ext a
      by_cases ha : a=0
      · subst a
        rw [coeff_C,ite_eq_left rfl]
        rfl
      · rw [coeff_C,ite_eq_right (Ne.symm ha)]
        by_contra hn
        exact ha (h a (mem_support_iff.mpr hn))
    exact hp.not_isUnit (H.symm ▸ hc.map C)
  obtain ⟨a,ha,han⟩ := H
  have Ha : ∃ i, 0<a i := by
    by_contra! h
    apply han
    ext i
    exact Nat.eq_zero_of_le_zero (h i)
  obtain ⟨i,hi⟩ := Ha
  let τ := {j : σ // j≠i}
  let n := Fintype.card τ
  let e : Option (Fin n) ≃ σ :=
    (Equiv.optionCongr (Fintype.equivFin τ).symm).trans (Equiv.optionSubtypeNe i)
  let L := renameEquiv ℤ e.symm
  let W := L V
  have hpW : Prime W := by
    exact (MulEquiv.prime_iff L.toMulEquiv).mpr hp
  have hcW : IsUnit (constantCoeff W) := by
    change IsUnit (constantCoeff (rename e.symm V))
    rwa [constantCoeff_rename]
  have hW (z : Option (Fin n)→ℂ) (hz : ∀ i,‖z i‖<1) :
      eval₂ (algebraMap ℤ ℂ) z W≠0 := by
    change eval₂ (algebraMap ℤ ℂ) z (rename e.symm V)≠0
    rw [eval₂_rename]
    exact hV _ (fun j => hz (e.symm j))
  let u := Finsupp.mapDomain e.symm a
  have hu : u∈W.support := by
    rw [mem_support_iff]
    change (rename e.symm V).coeff (Finsupp.mapDomain e.symm a)≠0
    rw [coeff_rename_mapDomain _ e.symm.injective]
    exact mem_support_iff.mp ha
  have he : e none=i := by
    change Equiv.optionSubtypeNe i none=i
    exact Equiv.optionSubtypeNe_none _
  have hun : 0<u none := by
    change 0<(Finsupp.mapDomain e.symm a) none
    rw [←show e.symm i=none by rw [←he,Equiv.symm_apply_apply],
      Finsupp.mapDomain_apply_of_injective e.symm.injective]
    exact hi
  obtain ⟨b,_,c,_,hne,hd⟩ := stable_prime_divides_mann_binomial_axis n W hpW hcW hW u hu hun
  let m := mannExponent W.support.card
  have hm : 0<m := by
    unfold m mannExponent
    exact Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  refine ⟨Finsupp.mapDomain e (m • b), Finsupp.mapDomain e (m • c), ?_, ?_⟩
  · intro h
    have H := (Finsupp.mapDomain_injective e.injective) h
    apply hne
    ext j
    have Hj := DFunLike.congr_fun H j
    simp only [Finsupp.smul_apply,nsmul_eq_mul] at Hj
    exact Nat.eq_of_mul_eq_mul_left hm Hj
  · have H := map_dvd L.symm hd
    change L.symm (L V) ∣ rename e (mannBinomial m b c) at H
    simpa [mannBinomial,rename_monomial] using H

#print axioms stable_prime_divides_binomial
end KiwiLean.P3a
