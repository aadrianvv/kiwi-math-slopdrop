import KiwiLean.R404.Dec23RetagRoutes
/-! The critical minimum cut is completely saturated. For any successful
k disjoint paths, the pivot and its k-1 exceptional sites biject with
these paths; each path visits its own cut vertex and no other one. -/
noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

theorem crossing_cut_bijection {V:Type*}{E:V→V→Prop}{A B U:Set V}{v:V}{k:ℕ}
    (Z:Finset V)(small:Z.card<k)
    (miss:¬avoidTrack E A B U Z)
    (P:Fin k→Track (gated E (insert v U)) (A∩insert v U) (B∩insert v U))
    (dis:Pairwise (Disjoint on (fun i=>(P i).used))):
    ∃e:Fin k≃↥(insert v Z),∀i(y:↥(insert v Z)),y.val∈(P i).used ↔ e i=y:=by
  let C:=insert v Z
  have meet(i:Fin k):∃y:↥C,y.val∈(P i).used:=by
    by_contra! h
    have away:(P i).used⊆U:=by
      intro y hy
      rcases used_open (P i) hy with eq|yes
      · exact (h ⟨v,Finset.mem_insert_self _ _⟩ (eq ▸ hy)).elim
      · exact yes
    apply miss
    refine ⟨retag (P i) away,disjoint_left.mpr ?_⟩
    intro y hy hz
    exact h ⟨y,Finset.mem_insert_of_mem hz⟩ hy
  choose f hits using meet
  have inj:Injective f:=by
    intro i j ij
    by_contra ne
    exact disjoint_left.mp (dis ne) (hits i) (by rw [ij];exact hits j)
  have size:Fintype.card (Fin k)=Fintype.card ↥C:=by
    apply le_antisymm (Fintype.card_le_of_injective f inj)
    simp only [Fintype.card_fin,Fintype.card_coe]
    exact (Finset.card_insert_le _ _).trans (by omega)
  let e:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩)
  refine ⟨e,?_⟩
  intro i y
  constructor
  · intro yh
    obtain ⟨j,rfl⟩:=e.surjective y
    by_contra diff
    have ij:i≠j:=fun eq=>diff (congrArg e eq)
    exact disjoint_left.mp (dis ij) yh (hits j)
  · rintro rfl;exact hits i

theorem exact_pivot_separator {V:Type*}[Fintype V]{E:V→V→Prop}{A B U:Set V}{v:V}{k:ℕ}
    (out:v∉U)(yes:Packs k (gated E (insert v U)) (A∩insert v U) (B∩insert v U))
    (no:¬Packs k (gated E U) (A∩U) (B∩U)):
    ∃Z:Finset V,Z.card+1=k ∧ (Z:Set V)⊆U ∧ avoidTrack E A B (insert v U) Z ∧
       ¬avoidTrack E A B U Z ∧
       ∀(P:Fin k→Track (gated E (insert v U)) (A∩insert v U) (B∩insert v U)),
         Pairwise (Disjoint on (fun i=>(P i).used)) →
         ∃e:Fin k≃↥(insert v Z),∀i(y:↥(insert v Z)),y.val∈(P i).used ↔ e i=y:=by
  obtain ⟨Z,small,sub,hit,miss⟩:=single_site_pivot_after_deleting yes no
  have ex:=crossing_cut_bijection (v:=v) Z small miss
  obtain ⟨P,dis⟩:=yes
  obtain ⟨e,_⟩:=ex P dis
  have card:=Fintype.card_congr e
  have vz:v∉Z:=fun hz=>out (sub hz)
  simp only [Fintype.card_fin,Fintype.card_coe,Finset.card_insert_of_notMem vz] at card
  exact ⟨Z,card.symm,sub,hit,miss,ex⟩

#print axioms crossing_cut_bijection
#print axioms exact_pivot_separator
end KiwiLean.R404.VertexMenger