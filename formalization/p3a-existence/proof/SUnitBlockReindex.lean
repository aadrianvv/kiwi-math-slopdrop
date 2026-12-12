import SUnitFrequencyBlockBound
import MomentBadTuples

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem minimal_univ_zero_sum_equiv_imp {ι κ K : Type*} [Fintype ι] [Fintype κ] [AddCommGroup K]
    (e : ι≃κ) (f : κ→K) (h : minimalZeroSum (f∘e) Finset.univ) :
    minimalZeroSum f Finset.univ := by
  classical
  rcases h with ⟨h₁,h₂,h₃⟩
  refine ⟨by simpa only [Finset.card_univ,Fintype.card_congr e] using h₁,
    (e.sum_comp f).symm.trans h₂,?_⟩
  intro I hI hIn h0
  let J := I.map e.symm.toEmbedding
  have HJ : J.map e.toEmbedding=I := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hjx⟩ := Finset.mem_map.mp hx
      obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp hj
      change e j=x at hjx
      change e.symm i=j at hij
      rw [←hjx,←hij,e.apply_symm_apply]
      exact hi
    · intro hx
      exact Finset.mem_map.mpr ⟨e.symm x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,e.apply_symm_apply x⟩
  have hJ : J ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    intro he
    have hh := congrArg (Finset.map e.toEmbedding) he
    rw [HJ,Finset.map_univ_equiv] at hh
    exact hI.ne hh
  have hs : ∑ j∈J,(f∘e) j=0 := by
    rw [Finset.sum_map]
    simpa only [Equiv.coe_toEmbedding,Function.comp_apply,Equiv.apply_symm_apply] using h0
  exact h₃ J hJ hIn.map hs

theorem minimal_univ_zero_sum_equiv {ι κ K : Type*} [Fintype ι] [Fintype κ] [AddCommGroup K]
    (e : ι≃κ) (f : κ→K) :
    minimalZeroSum (f∘e) Finset.univ ↔ minimalZeroSum f Finset.univ := by
  refine ⟨minimal_univ_zero_sum_equiv_imp e f,?_⟩
  intro h
  have hcomp : (f∘e)∘e.symm=f := by funext i; simp
  rw [←hcomp] at h
  exact minimal_univ_zero_sum_equiv_imp e.symm (f∘e) h

noncomputable def smoothMomentK (S : Finset ℕ) (M : ℝ) (n : ℕ) : ℝ :=
  (smoothProjectivePatternList (n-1) S).card*M

theorem smooth_minimal_block_uniform_bound {ι ν : Type*} [Fintype ν]
    (C : Finset ι) (S : Finset ℕ) (f : ν→ℤ) (hf : Function.Injective f)
    (hf₀ : ∀ i,f i≠0) (hfS : ∀ i,(f i).natAbs.primeFactors⊆S)
    (a : ν→ℝ) (ha : ∀ i,0≤a i) (M δ : ℝ) (hM : 0≤M)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hA : ∀ i,a i≤δ) (hMass : ∑ i,(a i)^2≤M) :
    (∑ x∈localMinimalWords C (fun i => (f i:ℚ)),∏ i,a (x i)) ≤
      smoothMomentK S M C.card * (if 3≤C.card then δ else 1) := by
  classical
  by_cases HC : 2≤C.card
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, C.card=k+2 := ⟨C.card-2,by omega⟩
    let e : Fin (k+2)≃C := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hk])
    let E : (C→ν)≃(Fin (k+2)→ν) := Equiv.arrowCongr e.symm (Equiv.refl ν)
    have hEq :
        (∑ x∈localMinimalWords C (fun i => (f i:ℚ)),∏ i,a (x i)) =
          ∑ y∈Finset.univ.filter (fun y : Fin (k+2)→ν =>
            minimalZeroSum (fun i => (f (y i):ℚ)) Finset.univ),∏ i,a (y i) := by
      apply Finset.sum_equiv E
      · intro x
        simp only [localMinimalWords,Finset.mem_filter,Finset.mem_univ,true_and]
        have h := minimal_univ_zero_sum_equiv e (fun j => (f (x j):ℚ))
        exact h.symm
      · intro x _
        exact Fintype.prod_equiv e.symm _ _ (fun j => by simp [E])
    rw [hEq,hk]
    have K := smooth_frequency_block_mass_bound k S f hf hf₀ hfS a ha δ hδ hA
    have Hpow : δ^k ≤ (if 3≤k+2 then δ else 1) := by
      cases k with
      | zero => norm_num
      | succ k =>
        rw [ite_eq_left (by omega : 3≤k+1+2),pow_succ]
        exact mul_le_of_le_one_left hδ (pow_le_one₀ (n:=k) hδ hδ1)
    have D := mul_le_mul Hpow hMass (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (by split <;> positivity : 0≤(if 3≤k+2 then δ else 1))
    exact K.trans (by
      rw [smoothMomentK,show k+2-1=k+1 by omega]
      calc
        _ ≤ (smoothProjectivePatternList (k+1) S).card*((if 3≤k+2 then δ else 1)*M) :=
          mul_le_mul_of_nonneg_left D (by positivity)
        _ = _ := by ring)
  · have H : localMinimalWords C (fun i => (f i:ℚ))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := ((Finset.mem_filter.mp hx).2).1
      rw [Finset.card_univ,Fintype.card_coe] at h
      exact HC h
    rw [H,Finset.sum_empty,smoothMomentK]
    exact mul_nonneg (mul_nonneg (by positivity) hM) (by split <;> positivity)

#print axioms smooth_minimal_block_uniform_bound
end KiwiLean.P3a
