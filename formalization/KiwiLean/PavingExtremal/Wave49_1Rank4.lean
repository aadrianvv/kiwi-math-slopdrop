import KiwiLean.PavingExtremal.Wave49_1Large

namespace KiwiLean.Wave49_1
open scoped BigOperators
variable {E : Type*} [DecidableEq E]

theorem rank4_packing_upper (H : Finset E) (A : Finset (Finset E))
    (h : IsPacking H 4 A) : A.card≤H.card/2 := by
  have hd : ∀ U∈A, ∀ V∈A, U≠V → Disjoint U V := by
    intro U hu V hv hn
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h' := h.2 _ hu _ hv hn
    have hp := Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩
    omega
  have hi : A.biUnion (fun x => x)⊆H := by
    intro x hx
    obtain ⟨U,hU,hxU⟩ := Finset.mem_biUnion.mp hx
    exact (h.1 _ hU).1 hxU
  have hp := Finset.card_le_card hi
  rw [Finset.card_biUnion hd] at hp
  have e : (∑ U∈A,U.card) = ∑ _U∈A,2 := Finset.sum_congr rfl
    (fun U hu => (h.1 _ hu).2)
  rw [e] at hp
  rw [Finset.sum_const_nat (fun _ _ => rfl)] at hp
  omega

theorem rank4_packing_attained (H : Finset E) :
    ∃ A, IsPacking H 4 A ∧ A.card=H.card/2 := by
  classical
  let f := (H.equivFin).symm
  let idx (i : Fin (H.card/2)) (b : Fin 2) : Fin H.card :=
    ⟨2*i.val+b.val,by omega⟩
  let hit (i : Fin (H.card/2)) (b : Fin 2) : E := (f (idx i b)).val
  have mem (i b) : hit i b∈H := (f (idx i b)).property
  let pair (i : Fin (H.card/2)) : Finset E := {hit i 0,hit i 1}
  have inject (i j : Fin (H.card/2)) (b c : Fin 2) (e : hit i b=hit j c) :
      i=j ∧ b=c := by
    have q := congrArg Fin.val (f.injective (Subtype.ext e))
    change 2*i.val+b.val=2*j.val+c.val at q
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  have dif (i : Fin (H.card/2)) : hit i 0≠hit i 1 := fun e => by
    have h := (inject i i 0 1 e).2
    contradiction
  have pc (i : Fin (H.card/2)) : (pair i).card=2 := by
    apply Finset.card_pair
    exact dif i
  have dis (i j : Fin (H.card/2)) (h : i≠j) : Disjoint (pair i) (pair j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    change x∈({hit i 0,hit i 1} : Finset E) at hx
    change x∈({hit j 0,hit j 1} : Finset E) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with e|e <;> rcases hy with f'|f' <;>
      exact h (inject i j _ _ (e.symm.trans f')).1
  have hp : Function.Injective pair := by
    intro i j e
    by_contra h
    have he := dis i j h
    rw [←e] at he
    have hm : hit i 0 ∈ pair i := Finset.mem_insert_self _ _
    exact Finset.disjoint_left.mp he hm hm
  let A := Finset.univ.map (⟨pair,hp⟩ : Fin (H.card/2) ↪ Finset E)
  refine ⟨A,⟨?_,?_⟩,by simp [A]⟩
  · intro U hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    refine ⟨?_,pc i⟩
    intro x hx
    change x∈({hit i 0,hit i 1} : Finset E) at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem i 0
    · exact mem i 1
  · intro U hu V hv h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    have d := dis i j (fun e => h (e ▸ rfl))
    change (pair i∩pair j).card+2≤2
    rw [Finset.disjoint_iff_inter_eq_empty.mp d,Finset.card_empty]

#print axioms rank4_packing_upper
#print axioms rank4_packing_attained
end KiwiLean.Wave49_1
