import MannDenseMinpoly
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators IntermediateField

/-- The two bad prime patterns from Mann's theorem force all exponent
residues in a minimal rational vanishing block to agree. -/
theorem mann_prime_residue_step {ι : Type*} (T : Finset ι) (c : ι→ℚ)
    (e : ι→ℕ) (z : ℂ) (p d : ℕ) (hp : p.Prime) (hd : 0<d)
    (hz : IsPrimitiveRoot z (p*d))
    (hT : ∑ i∈T,(c i:ℂ)*z^e i=0)
    (hmin : ∀ V ⊂ T, V.Nonempty → (∑ i∈V,(c i:ℂ)*z^e i)≠0)
    (hbad : p∣d ∨ T.card<p) :
    ∀ i∈T,∀ j∈T,e i%p=e j%p := by
  classical
  let K := ℚ⟮z^p⟯
  let ξ : K := IntermediateField.AdjoinSimple.gen ℚ (z^p)
  let a (i : ι) : K := (algebraMap ℚ K) (c i)*ξ^(e i/p)
  let r (i : ι) := e i%p
  let P := groupedMonomialSum T a r
  have ha (i : ι) : algebraMap K ℂ (a i)*z^r i=(c i:ℂ)*z^e i := by
    have H : algebraMap K ℂ ξ=z^p := rfl
    simp only [a,r,map_mul,map_pow,H]
    rw [mul_assoc,←pow_mul,←pow_add,Nat.div_add_mod]
    rw [←IsScalarTower.algebraMap_apply ℚ K ℂ]
    rfl
  have hP : aeval z P=0 := by
    rw [show P=groupedMonomialSum T a r from rfl, groupedMonomialSum_eval]
    simp_rw [ha]
    exact hT
  have hPdeg : P.natDegree≤p-1 := groupedMonomialSum_degree T a r _ (fun i _ =>
    Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos))
  have hi : IsIntegral K z := ⟨X^(p*d)-1,monic_X_pow_sub_C (1:K) (Nat.mul_pos hp.pos hd).ne',
    by simp [hz.pow_eq_one]⟩
  have hdeg := prime_step_minpoly_degree z p d hp hd hz
  change (minpoly K z).natDegree = _ at hdeg
  have hP0 : P=0 := by
    by_cases h : p∣d
    · rw [ite_eq_left h] at hdeg
      refine aeval_zero_under_minpoly_degree z hi P ?_ hP
      rw [hdeg]
      exact lt_of_le_of_lt hPdeg (Nat.sub_lt hp.pos Nat.one_pos)
    · rw [ite_eq_right h] at hdeg
      have hCard : T.card<p := hbad.resolve_left h
      have hI : ¬Finset.range p ⊆ T.image r := by
        intro hS
        have H := Finset.card_le_card hS
        rw [Finset.card_range] at H
        exact (not_le_of_gt hCard) (H.trans Finset.card_image_le)
      obtain ⟨j,hj,hjT⟩ : ∃ j∈Finset.range p,j∉T.image r := by
        by_contra! h
        exact hI (fun _ hx => h _ hx)
      have h0 : P.coeff j=0 := by
        rw [show P=groupedMonomialSum T a r from rfl,groupedMonomialSum_coeff]
        have he : T.filter (fun i => r i=j)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          exact hjT (Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)
        rw [he,Finset.sum_empty]
      exact aeval_zero_missing_coefficient z hi P (hdeg ▸ hPdeg) hP j
        (coprime_prime_step_minpoly_dense z p d hp hd hz h j (Finset.mem_range.mp hj)) h0
  exact minimal_block_grouped_zero_forces_equal T a r z
    (fun V hV hVn => by simpa only [ha] using hmin V hV hVn) hP0

#print axioms mann_prime_residue_step
end KiwiLean.P3a
