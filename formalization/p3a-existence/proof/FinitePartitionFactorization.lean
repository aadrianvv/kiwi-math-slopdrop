import ZeroSumPartition
import SUnitFinitePatternCover

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def finitePartitionIndexEquiv {ι : Type*} [Fintype ι]
    (B : Finset (Finset ι)) (hcover : B.biUnion id=Finset.univ)
    (hdisj : (B : Set (Finset ι)).PairwiseDisjoint id) :
    (Σ b : B, (↑b : Finset ι)) ≃ ι :=
  Equiv.ofBijective (fun p => p.2.val) (by
    constructor
    · rintro ⟨b,u⟩ ⟨c,v⟩ h
      change u.val=v.val at h
      have hbc : b=c := by
        by_contra hb
        have hne : b.val≠c.val := fun h => hb (Subtype.ext h)
        have H : Disjoint b.val c.val := hdisj b.property c.property hne
        exact (Finset.disjoint_left.mp H) u.property (h.symm ▸ v.property)
      subst c
      have he : u=v := Subtype.ext h
      subst v
      rfl
    · intro t
      have ht : t∈B.biUnion id := hcover.symm ▸ Finset.mem_univ _
      obtain ⟨b,hb,htb⟩ := Finset.mem_biUnion.mp ht
      exact ⟨⟨⟨b,hb⟩,⟨t,htb⟩⟩,rfl⟩)

theorem finitePartitionIndexEquiv_apply {ι : Type*} [Fintype ι]
    (B : Finset (Finset ι)) (hcover : B.biUnion id=Finset.univ)
    (hdisj : (B : Set (Finset ι)).PairwiseDisjoint id)
    (x : Σ b : B, (↑b : Finset ι)) :
    finitePartitionIndexEquiv B hcover hdisj x=x.2.val := rfl

theorem finite_partition_factorization {ι ν : Type*} [Fintype ι] [Fintype ν]
    (B : Finset (Finset ι)) (hcover : B.biUnion id=Finset.univ)
    (hdisj : (B : Set (Finset ι)).PairwiseDisjoint id)
    (T : (b : B)→Finset ((↑b : Finset ι)→ν)) (a : ν→ℝ) :
    (∑ x : ι→ν, if ∀ b : B, (fun i : (↑b : Finset ι) => x i.val)∈T b then ∏ i,a (x i) else 0) =
      ∏ b : B,∑ x∈T b,∏ i,a (x i) := by
  classical
  let e := finitePartitionIndexEquiv B hcover hdisj
  let E : ((b : B)→(↑b : Finset ι)→ν) ≃ (ι→ν) :=
    (Equiv.piCurry _).symm.trans (Equiv.arrowCongr e (Equiv.refl ν))
  let G (x : ι→ν) :=
    if ∀ b : B, (fun i : (↑b : Finset ι) => x i.val)∈T b then ∏ i,a (x i) else 0
  change (∑ x,G x)=_
  rw [←E.sum_comp]
  have HE (x : (b : B)→(↑b : Finset ι)→ν) (b : B) (i : (↑b : Finset ι)) : E x i.val=x b i := by
    change x (e.symm i.val).1 (e.symm i.val).2=x b i
    rw [show e.symm i.val=⟨b,i⟩ from e.symm_apply_eq.mpr rfl]
  have hprod (x : (b : B)→(↑b : Finset ι)→ν) :
      (∏ i,a (E x i)) = ∏ b : B,∏ i,a (x b i) := by
    rw [←e.prod_comp, Fintype.prod_sigma]
    simp only [e,finitePartitionIndexEquiv_apply,HE]
  simp_rw [G,HE,hprod]
  rw [Finset.prod_univ_sum,←Finset.sum_filter]
  congr 1
  ext x
  simp

#print axioms finite_partition_factorization
end KiwiLean.P3a
