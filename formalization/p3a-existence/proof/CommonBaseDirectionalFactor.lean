import PrimitiveDirectionDivisor
import ValuationPolynomialMass
import CommonBase
import DirectionalMassTotal

namespace KiwiLean.P3a
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

theorem projection_of_directional_factor {σ : Type*} (u : σ→₀ℕ) (r : σ)
    (D : MvPolynomial σ ℤ) (hD : ∀ a ∈ D.support, ∃ k : ℕ, a = k • u) :
    directionProjectionRing u r D =
      AddMonoidAlgebra.single (0:σ→ℤ) (MvPolynomial.eval (fun _ => (1:ℤ)) D) := by
  classical
  rw [directionProjectionRing_eq_sum,polynomial_eval_one_as_sum]
  have H (a : σ→₀ℕ) (ha : a ∈ D.support) : directionProjection u r a = 0 := by
    obtain ⟨k,rfl⟩ := hD a ha
    funext j
    simp only [directionProjection_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,Nat.cast_mul,Pi.zero_apply]
    ring
  rw [Finset.sum_congr rfl (fun a ha => congrArg
    (fun z => AddMonoidAlgebra.single z (D.coeff a)) (H a ha))]
  exact (map_sum (AddMonoidAlgebra.singleAddHom (R:=ℤ) (0:σ→ℤ))
    D.coeff D.support).symm

/-- A directional reduced factor of full mass forces every weight valuation
onto one line. The gcd-one condition then moves the line through the origin. -/
theorem common_base_vectors_of_mass_factor {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset ℕ) (w : ι→ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ i, 0 < w i) (hws : ∀ i, (w i).primeFactors ⊆ S)
    (N : ℕ) (hrep : ∀ n ≥ N, ∃ x : ι→ℕ, (∑ i,w i*x i)=n)
    (u : S→₀ℕ) (r : S) (hur : 0 < u r) (_hu : u ≠ 0)
    (hgu : Finset.univ.gcd (fun i => u i)=1)
    (D : MvPolynomial S ℤ) (hD : ∀ a ∈ D.support, ∃ k : ℕ, a = k • u)
    (hdiv : D ∣ weightMvPolynomial S w)
    (hDcard : MvPolynomial.eval (fun _ => (1:ℤ)) D = (Fintype.card ι:ℤ)) :
    ∃ k : ι→ℕ, (∃ i, k i = 0) ∧
      (∀ i, valuationMonomial S (w i) = k i • u) ∧
      1 < valuationProduct S (⇑u) ∧ ∀ i, w i = valuationProduct S (⇑u) ^ k i := by
  classical
  let V (i : ι) := valuationMonomial S (w i)
  let f (i : ι) := directionProjection u r (V i)
  obtain ⟨K,hK⟩ := hdiv
  have H := congrArg (directionProjectionRing u r) hK
  rw [map_mul,projection_of_directional_factor u r D hD,hDcard] at H
  have he (z : S→ℤ) :
      ((Finset.univ.filter (fun i => f i=z)).card:ℤ) =
        (Fintype.card ι:ℤ)*(directionProjectionRing u r K).coeff z := by
    have H' := congrArg (fun P : AddMonoidAlgebra ℤ (S→ℤ) => P.coeff z) H
    rw [AddMonoidAlgebra.coeff_single_zero_mul] at H'
    simp only [weightMvPolynomial,map_sum,directionProjectionRing_monomial,
      AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,Finsupp.finsetSum_apply,
      Finsupp.single_apply] at H'
    rw [Finset.card_filter]
    push_cast
    exact H'
  have hf (i j : ι) : f i = f j := by
    let T := Finset.univ.filter (fun a => f a=f j)
    have hj : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have hpos : (0:ℤ) < (T.card:ℤ) := by exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩
    have hle : T.card ≤ Fintype.card ι := Finset.card_le_univ _
    have hdpos : (0:ℤ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hE := he (f j)
    change (T.card:ℤ) = _ at hE
    have hcoef : (0:ℤ) < (directionProjectionRing u r K).coeff (f j) := by
      exact pos_of_mul_pos_right (hE ▸ hpos) hdpos.le
    have hc1 : 1 ≤ (directionProjectionRing u r K).coeff (f j) := by omega
    have HD : (Fintype.card ι:ℤ) ≤ T.card := by
      rw [hE]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hc1 hdpos.le
    have hCe : T.card = Fintype.card ι := le_antisymm hle (by exact_mod_cast HD)
    have ht : T = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hCe.ge)
    have hi : i ∈ T := ht.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨i0,_,hmin⟩ := (Finset.univ : Finset ι).exists_min_image
    (fun i => V i r) Finset.univ_nonempty
  have hline (i : ι) : ∃ k : ℕ, V i = V i0 + k • u := by
    rcases (directional_project_eq_iff_primitive_shift u (V i) (V i0) r hur hgu).mp (hf i i0) with h | ⟨k,hk⟩
    · exact h
    · have he := DFunLike.congr_fun hk r
      simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at he
      have hh := hmin i (Finset.mem_univ i)
      change V i0 r ≤ V i r at hh
      have hk0 : k = 0 := (mul_eq_zero.mp (show k*u r=0 by omega)).resolve_right hur.ne'
      rw [hk0,zero_smul,add_zero] at hk
      exact ⟨0,by simp [hk]⟩
  let k (i : ι) := if i = i0 then 0 else Classical.choose (hline i)
  have hk (i : ι) : V i = V i0 + k i • u := by
    by_cases h : i = i0
    · simp [k,h]
    · simpa only [k,ite_eq_right h] using Classical.choose_spec (hline i)
  have hV0 : V i0 = 0 := by
    ext j
    obtain ⟨i,hi⟩ := zero_valuation_of_eventual_representability w N hrep (hS j.val j.property)
    have H := DFunLike.congr_fun (hk i) j
    change V i j = V i0 j + (k i • u) j at H
    have hi' : V i j = 0 := by simp [V,valuationVector,hi]
    rw [hi'] at H
    simpa only [Finsupp.zero_apply] using (show V i0 j = 0 by omega)
  have hk' (i : ι) : V i = k i • u := by simpa only [hV0,zero_add] using hk i
  refine ⟨k,⟨i0,by simp [k]⟩,hk',?_,fun i => ?_⟩
  · have H := Finset.single_le_prod (f:=fun q : S => q.val ^ u q)
      (fun q _ => Nat.one_le_pow _ _ (hS q.val q.property).pos) (Finset.mem_univ r)
    exact (one_lt_pow₀ (hS r.val r.property).one_lt hur.ne').trans_le H
  · rw [←valuationProduct_vector S (hw i).ne' (hws i)]
    unfold valuationProduct
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    have H := DFunLike.congr_fun (hk' i) p
    have HE : valuationVector S (w i) p = k i * u p := by
      simpa only [V,valuationMonomial_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using H
    rw [HE,mul_comm,pow_mul]

#print axioms common_base_vectors_of_mass_factor
end KiwiLean.P3a
