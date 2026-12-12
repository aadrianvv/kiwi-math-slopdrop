import FinitePartitionFactorization

namespace KiwiLean.P3a
open scoped BigOperators Classical

def partitionMinimalFor {ι ν : Type*} [Fintype ι] (f : ν→ℚ)
    (x : ι→ν) (B : Finset (Finset ι)) : Prop :=
  B.biUnion id=Finset.univ ∧ (B : Set (Finset ι)).PairwiseDisjoint id ∧
  ∀ C∈B,minimalZeroSum (f∘x) C

def partitionPairsFor {ι ν : Type*} [Fintype ι] (f : ν→ℚ)
    (x : ι→ν) (B : Finset (Finset ι)) : Prop :=
  partitionMinimalFor f x B ∧ ∀ C∈B,C.card=2

theorem bad_zero_sum_has_large_block_partition {ι ν : Type*} [Fintype ι]
    (f : ν→ℚ) (hf : ∀ i,f i≠0) (x : ι→ν) (hx : ∑ i,f (x i)=0)
    (hn : ¬∃ B,partitionPairsFor f x B) :
    ∃ B,partitionMinimalFor f x B ∧ ∃ C∈B,3≤C.card := by
  obtain ⟨B,h₁,h₂,h₃⟩ := finite_zero_sum_partition Finset.univ (f∘x) (fun i _ => hf _) hx
  refine ⟨B,⟨h₁,h₂,h₃⟩,?_⟩
  by_contra! h
  apply hn
  exact ⟨B,⟨h₁,h₂,h₃⟩,fun C hC => by have hlo := (h₃ C hC).1; have hhi := h C hC; omega⟩

theorem minimal_zero_sum_restrict_iff {ι ν : Type*}
    (f : ν→ℚ) (x : ι→ν) (C : Finset ι) :
    minimalZeroSum (f∘x) C ↔
      minimalZeroSum (fun i : C => f (x i.val)) Finset.univ := by
  classical
  let e : C ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  have H (S : Finset C) :
      minimalZeroSum (f∘x) (S.map e) ↔ minimalZeroSum (fun i : C => f (x i.val)) S := by
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨by simpa using h₁,by simpa [e] using h₂,?_⟩
      intro U hU hUn hU0
      apply h₃ (U.map e) (Finset.map_ssubset_map.mpr hU) (hUn.map)
      simpa [e] using hU0
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨by simpa using h₁,by simpa [e] using h₂,?_⟩
      intro U hU hUn hU0
      let V := (Finset.univ : Finset C).filter (fun j => j.val∈U)
      have VU : V.map e=U := by
        ext t
        rw [Finset.mem_map]
        constructor
        · rintro ⟨j,hj,rfl⟩
          exact (Finset.mem_filter.mp hj).2
        · intro ht
          have htC : t∈C := by
            obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (hU.le ht)
            exact j.property
          exact ⟨⟨t,htC⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
      have hV : V ⊂ S := Finset.map_ssubset_map.mp (VU.symm ▸ hU)
      have hn : V.Nonempty := Finset.map_nonempty.mp (VU.symm ▸ hUn)
      apply h₃ V hV hn
      rw [←VU,Finset.sum_map] at hU0
      exact hU0
  have hh : (Finset.univ : Finset C).map e=C := by
    ext x
    rw [Finset.mem_map]
    exact ⟨fun ⟨i,_,h⟩ => h ▸ i.property,fun hx => ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩⟩
  simpa only [hh] using H Finset.univ

#print axioms minimal_zero_sum_restrict_iff
end KiwiLean.P3a
