module

public import KiwiLean.SpeyerP2bcSupport.P2bFullLossPositiveJoin

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem terminalBlock_subset_part_iff (R : Matroid E) (s : Finset (TerminalIdx R)) (i : TerminalIdx R) :
    terminalBlock R i⊆terminalPart R s ↔ i∈s := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := terminalBlock_nonempty R i
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h hx)
    obtain ⟨hj',hxj⟩ := mem_iUnion.mp hj
    have e : j=i := by
      by_contra hn
      exact Set.disjoint_left.mp (terminalBlock_disjoint R hn) hxj hx
    exact e ▸ hj'
  · intro hi x hx
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx⟩⟩

theorem positiveComponents_restrict_terminalPart_iff (R : Matroid E) (s : Finset (TerminalIdx R)) :
    let _ := Fintype.ofFinite (TerminalIdx R)
    AllPositiveComponents (R ↾ terminalPart R s) ↔ s⊆positiveTerminal R := by
  intro inst
  let : Fintype (TerminalIdx R) := inst
  have K : alwaysSaturated R (terminalPart R s) :=
    terminalUnion_saturated R (terminalBlock R) (terminalBlock_alwaysSaturated R) s
  rw [terminalBlock_restrict_exterior_iff R K]
  exact ⟨fun h i hi=>(positiveTerminal_mem R i).mpr (h i ((terminalBlock_subset_part_iff R s i).mpr hi)),
    fun h i hi=>(positiveTerminal_mem R i).mp (h ((terminalBlock_subset_part_iff R s i).mp hi))⟩

theorem receiverMarkedAppendable_contract_eq_exterior (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll)
    (L T : Matroid (Option E)) (d : Disjoint L.E T.E)
    (hq : D.model j=L.disjointSum T d)
    (hr : T.E⊆range (oldEmbed : E ↪ Option E))
    (F : {G : Set E // C G}) (hW : alwaysSaturated (T.comap (oldEmbed : E ↪ Option E)) (F.val)ᶜ)
    (hF : receiverMarkedAppendable N C cut hAll D j F) :
    N ／ F.val=(T.comap (oldEmbed : E ↪ Option E)) ↾ (F.val)ᶜ := by
  obtain ⟨y,hy,hyI⟩ := j.val.property
  have K := (receiverMarkedAppendable_iff_exterior N C cut ng hAll D j y hyI L T d hq
    oldEmbed rfl hr _ hW).mpr ⟨F,compl_compl F.val |>.symm,hF⟩
  have H := K.2.2.2
  rwa [ng,←compl_eq_univ_sdiff,compl_compl] at H

theorem receiverMarkedAppendable_positive_boolean (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll)
    (L T : Matroid (Option E)) (d : Disjoint L.E T.E)
    (hq : D.model j=L.disjointSum T d)
    (hr : T.E⊆range (oldEmbed : E ↪ Option E))
    (hp : cleanGround (freeMarked N)) :
    let R := T.comap (oldEmbed : E ↪ Option E)
    ∃ tmax : Finset (TerminalIdx R), ∀ t : Finset (TerminalIdx R),
      (∃ (F : {G : Set E // C G}), F.val=(terminalPart R t)ᶜ ∧
        receiverMarkedAppendable N C cut hAll D j F ∧ AllPositiveComponents (N ／ F.val)) ↔ t⊆tmax := by
  intro R
  let : Fintype (TerminalIdx R) := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := receiverMarkedAppendable_boolean N C cut ng hAll D j L T d hq hr hp
    (terminalBlock R) (terminalBlock_alwaysSaturated R)
  use s∩positiveTerminal R
  intro t
  have H := hs t
  change (∃ F : {G : Set E // C G}, F.val=(terminalPart R t)ᶜ ∧
    receiverMarkedAppendable N C cut hAll D j F) ↔ t⊆s at H
  have P := positiveComponents_restrict_terminalPart_iff R t
  have K (F : {G : Set E // C G}) (he : F.val=(terminalPart R t)ᶜ)
      (hf : receiverMarkedAppendable N C cut hAll D j F) :
      AllPositiveComponents (N ／ F.val) ↔ t⊆positiveTerminal R := by
    have e : (F.val)ᶜ=terminalPart R t := by rw [he,compl_compl]
    have w : alwaysSaturated R (F.val)ᶜ := by
      rw [e]
      exact terminalUnion_saturated R (terminalBlock R) (terminalBlock_alwaysSaturated R) t
    have eq := receiverMarkedAppendable_contract_eq_exterior N C cut ng hAll D j L T d hq hr F w hf
    change N ／ F.val=R ↾ (F.val)ᶜ at eq
    rw [eq,e]
    exact P
  rw [Finset.subset_inter_iff]
  constructor
  · rintro ⟨F,he,hf,hp⟩
    exact ⟨H.mp ⟨F,he,hf⟩,(K F he hf).mp hp⟩
  · rintro ⟨ht,hp⟩
    obtain ⟨F,he,hf⟩ := H.mpr ht
    exact ⟨F,he,hf,(K F he hf).mpr hp⟩

#print axioms positiveComponents_restrict_terminalPart_iff
#print axioms receiverMarkedAppendable_contract_eq_exterior
#print axioms receiverMarkedAppendable_positive_boolean
end KiwiLean.Speyer.Structure.Penultimate
