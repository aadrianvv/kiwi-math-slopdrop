module

public import KiwiLean.SpeyerP2bcSupport.P2bAppendableUnion

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E J : Type} [Fintype E] [Fintype J]

def terminalUnion (block : J→Set E) (t : Finset J) : Set E := ⋃ i∈t, block i

omit [Fintype E] [Fintype J] in
theorem terminalUnion_empty (block : J→Set E) : terminalUnion block ∅=∅ := by
  ext x; simp [terminalUnion]

omit [Fintype E] [Fintype J] in
theorem terminalUnion_union (block : J→Set E) (s t : Finset J) :
    terminalUnion block (s∪t)=terminalUnion block s∪terminalUnion block t := by
  classical
  ext x
  simp only [terminalUnion,mem_iUnion,Finset.mem_union,mem_union]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact hi.elim (fun h=>Or.inl ⟨i,h,hx⟩) (fun h=>Or.inr ⟨i,h,hx⟩)
  · rintro (⟨i,hi,hx⟩|⟨i,hi,hx⟩)
    · exact ⟨i,Or.inl hi,hx⟩
    · exact ⟨i,Or.inr hi,hx⟩

omit [Fintype E] [Fintype J] in
theorem terminalUnion_mono (block : J→Set E) {s t : Finset J} (h : s⊆t) :
    terminalUnion block s⊆terminalUnion block t := by
  intro x hx
  simp only [terminalUnion,mem_iUnion] at hx ⊢
  obtain ⟨i,hi,H⟩ := hx
  exact ⟨i,h hi,H⟩

omit [Fintype J] in
theorem terminalUnion_saturated (R : Matroid E) (block : J→Set E)
    (h : ∀ i,alwaysSaturated R (block i)) (s : Finset J) :
    alwaysSaturated R (terminalUnion block s) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [terminalUnion_empty]; exact alwaysSaturated_empty R
  | insert j t _ ih =>
    rw [←Finset.singleton_union,terminalUnion_union]
    have K : terminalUnion block ({j} : Finset J)=block j := by ext x; simp [terminalUnion]
    rw [K]
    exact (alwaysSaturated_inter_union R (h j) ih).2.1

theorem receiverAppendable_empty (N R : Matroid E) (C : Set E→Prop)
    (y : Option E→ℝ) (he : N.E∈oldActiveLabels N C y) :
    receiverAppendable N R C y ∅ := by
  refine ⟨empty_subset _,alwaysSaturated_empty R,by simpa using he,?_⟩
  rw [sdiff_empty]
  apply matroid_eq_of_zRanks
  · rw [contract_ground,sdiff_self,restrict_ground_eq]
  · intro X hX
    rw [contract_ground,sdiff_self] at hX
    rw [Set.eq_empty_of_subset_empty hX]
    simp [zRank]

theorem receiver_appendable_boolean (N R : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hAll : C (univ : Set E))
    (y : Option E→ℝ) (hy : y∈matroidBasePolytope (freeMarked N))
    (hp : y none<1) (he : N.E∈oldActiveLabels N C y)
    (hmass : ∀ X,alwaysSaturated R X→subsetMass (fun i=>y (some i)) X=zRank R X)
    (block : J→Set E) (hblock : ∀ i,alwaysSaturated R (block i)) :
    ∃ tmax : Finset J, ∀ t : Finset J,
      receiverAppendable N R C y (terminalUnion block t) ↔ t⊆tmax := by
  classical
  let ok (t : Finset J) := receiverAppendable N R C y (terminalUnion block t)
  let A := (Finset.univ : Finset (Finset J)).filter ok
  let tmax := A.sup id
  have H (s t : Finset J) (hs : ok s) (ht : ok t) : ok (s∪t) := by
    unfold ok at *
    rw [terminalUnion_union]
    exact receiverAppendable_union N R C cut hAll y hy hp hs ht
  have D (s t : Finset J) (h : s⊆t) (ht : ok t) : ok s :=
    receiverAppendable_down N R C cut y hmass ht
      (terminalUnion_saturated R block hblock s) (terminalUnion_mono block h)
  have he' : ok ∅ := by
    unfold ok
    rw [terminalUnion_empty]
    exact receiverAppendable_empty N R C y he
  have P : ok tmax :=
    Finset.sup_induction (p:=ok) he' (fun s hs t ht=>H s t hs ht)
      (fun s hs=>(Finset.mem_filter.mp hs).2)
  refine ⟨tmax,fun t=>⟨fun h=>?_,fun h=>D _ _ h P⟩⟩
  apply Finset.le_sup (f:=id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

#print axioms receiver_appendable_boolean
end KiwiLean.Speyer.Structure.Penultimate
