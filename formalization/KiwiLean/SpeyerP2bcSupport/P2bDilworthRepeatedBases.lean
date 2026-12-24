module

public import KiwiLean.SpeyerP2bcSupport.P2bActivityCircuits

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem duplicated_image_ncard_le (e : E) (Y : Set (Option E)) :
    Y.ncard≤((fun u : Option E=>u.elim e id) '' Y).ncard+1 := by
  let g : Option E→E := fun u=>u.elim e id
  by_cases hn : none∈Y
  · have H := ncard_sdiff_singleton_add_one hn
    have hi : InjOn g (Y\{none}) := by
      intro i hi j hj h
      cases i with
      | none => exact (hi.2 rfl).elim
      | some a =>
        cases j with
        | none => exact (hj.2 rfl).elim
        | some b => exact congrArg some h
    have c := ncard_le_ncard (image_mono (f:=g) (sdiff_subset : Y\{none}⊆Y))
    rw [hi.ncard_image] at c
    exact H ▸ Nat.add_le_add_right c 1
  · have hi : InjOn g Y := by
      intro i hi j hj h
      cases i with
      | none => exact (hn hi).elim
      | some a =>
        cases j with
        | none => exact (hn hj).elim
        | some b => exact congrArg some h
    change Y.ncard≤(g '' Y).ncard+1
    rw [hi.ncard_image]
    omega

/-- Two independent sets covering a Dilworth-independent set can be chosen
to overlap at any one specified element and nowhere else. -/
theorem diagonal_indep_pairs_with_overlap (M : Matroid E) {I : Set E}
    (hI : diagonalDilworthIndep M I) {e : E} (he : e∈I) :
    ∃ A B, M.Indep A ∧ M.Indep B ∧ A∪B=I ∧ A∩B={e} := by
  let g : Option E→E := fun u=>u.elim e id
  let G := insert none (Option.some '' I)
  let N := (M.comap g) ↾ G
  have hN : N.E=G := restrict_ground_eq
  have hG : g '' G=I := by
    rw [Set.image_insert_eq,image_image]
    change insert e (id '' I)=I
    rw [Set.image_id,insert_eq_of_mem he]
  have H := twoPartition_of_rank_condition N N G hN hN (by
    intro Y hY
    by_cases hn : Y.Nonempty
    · have hYg : g '' Y⊆I := by rw [←hG]; exact image_mono hY
      have q := hI.2 (g '' Y) hYg (hn.image g)
      have hh := duplicated_image_ncard_le e Y
      have R : zRank N Y=zRank M (g '' Y) := by
        simp [N,zRank,(M.comap g).restrict_eRk_eq hY,eRk_comap]
      rw [R]
      simp only [zCard_ncard] at q ⊢
      change Y.ncard≤(g '' Y).ncard+1 at hh
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp [zRank,zCard])
  obtain ⟨L,R,hL,hR,hd,hU⟩ := H
  have hLI := comap_indep_iff.mp (restrict_indep_iff.mp hL).1
  have hRI := comap_indep_iff.mp (restrict_indep_iff.mp hR).1
  refine ⟨g '' L,g '' R,hLI.1,hRI.1,by rw [←image_union,hU,hG],?_⟩
  ext j
  constructor
  · rintro ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩
    have hab : a≠b := fun q=>disjoint_left.mp hd ha (q.symm ▸ hb)
    have E₀ : g a=g b := ha'.trans hb'.symm
    change j=e
    cases a with
    | none => exact ha'.symm
    | some a =>
      cases b with
      | none => exact hb'.symm
      | some b => exact (hab (congrArg some E₀)).elim
  · intro jh
    have jE : j=e := jh
    subst j
    have hm : none∈L∪R := by rw [hU]; exact mem_insert _ _
    have hs : some e∈L∪R := by rw [hU]; exact mem_insert_of_mem _ (mem_image_of_mem _ he)
    rcases hm with hm|hm <;> rcases hs with hs|hs
    · cases hLI.2 hm hs rfl
    · exact ⟨⟨none,hm,rfl⟩,⟨some e,hs,rfl⟩⟩
    · exact ⟨⟨some e,hs,rfl⟩,⟨none,hm,rfl⟩⟩
    · cases hRI.2 hm hs rfl

#print axioms diagonal_indep_pairs_with_overlap
end KiwiLean.Speyer.Structure.Penultimate
