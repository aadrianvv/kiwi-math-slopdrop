import KiwiLean.P25a.SequenceCriteria

/-! R407. A local test for total indiscernibility. Failure always
appears on changing a single entry while naming a finite list of pads
drawn from the row. The pads are disjoint from both endpoints. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {A : Set α} {D : Finset α}

structure FailedMove (G : GroupOn α) (A : Set α) (D : Finset α) (a b : α) (P : Finset α) :
    Prop where
  left : a ∈ A
  right : b ∈ A
  inside : ∀ t ∈ P, t ∈ A
  off_left : a ∉ P
  off_right : b ∉ P
  fail : ∀ g : G, Fixes G D g → Fixes G P g → g.val a ≠ b

theorem FailedMove.ne {a b : α} {P : Finset α} (e : FailedMove G A D a b P) :
    a ≠ b := e.fail 1 (fixes_one G _) (fixes_one G _)

theorem failed_move (large : A.Infinite) (bad : ¬SetIndiscernible G A D) :
    ∃ a b P, FailedMove G A D a b P := by
  classical
  by_contra! no
  apply bad
  intro n p q
  let E := (univ.image (Subtype.val ∘ p)) ∪ (univ.image (Subtype.val ∘ q))
  let T := A \ (E : Set α)
  let _ : Infinite T := (large.sdiff E.finite_toSet).to_subtype
  let r : Fin n ↪ T := Fin.valEmbedding.trans (Infinite.natEmbedding T)
  let u := Subtype.val ∘ r
  have move (v : Fin n ↪ A) (inE : ∀ i, (v i).val ∈ E) :
      MatchOrbit G D (Subtype.val ∘ v) u := by
    have dis (i j : Fin n) : u i ≠ (v j).val := fun e => (r i).property.2 (show u i ∈ E from e.symm ▸ inE j)
    let m (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then u i else (v i).val
    have inj (S : Finset (Fin n)) : Function.Injective (m S) := by
      intro i j h
      simp only [m] at h
      split_ifs at h
      · exact r.injective (Subtype.ext h)
      · exact (dis _ _ h).elim
      · exact (dis _ _ h.symm).elim
      · exact v.injective (Subtype.ext h)
    have step (S : Finset (Fin n)) : MatchOrbit G D (Subtype.val ∘ v) (m S) := by
      induction S using Finset.induction_on with
      | empty =>
          have eq : m ∅ = Subtype.val ∘ v := by ext i; simp [m]
          rw [eq]; exact MatchOrbit.refl ..
      | @insert i S hi ih =>
          apply ih.trans
          let P := (univ.erase i).image (m S)
          have inside : ∀ t ∈ P, t ∈ A := by
            intro t ht
            obtain ⟨j,_,rfl⟩ := mem_image.mp ht
            simp only [m]
            split
            · exact (r j).property.1
            · exact (v j).property
          have same (j : Fin n) (ji : j ≠ i) : m (insert i S) j = m S j := by simp [m,ji]
          have left : m S i ∉ P := by
            intro h
            obtain ⟨j,hj,he⟩ := mem_image.mp h
            exact (mem_erase.mp hj).1 (inj S he)
          have right : m (insert i S) i ∉ P := by
            intro h
            obtain ⟨j,hj,he⟩ := mem_image.mp h
            exact (mem_erase.mp hj).1 (inj (insert i S) ((same j (mem_erase.mp hj).1).trans he))
          by_contra fail
          refine no (m S i) (m (insert i S) i) P ⟨?_,?_,inside,left,right,?_⟩
          · simpa only [m,ite_eq_right hi] using (v i).property
          · simpa only [m,u,Function.comp_apply,ite_eq_left (mem_insert_self _ _)] using (r i).property.1
          intro g fg fp eq
          apply fail
          refine ⟨g,g.property,fg,fun j => ?_⟩
          by_cases ji : j = i
          · exact ji.symm ▸ eq
          rw [same j ji]
          exact fp _ (mem_image_of_mem _ (mem_erase.mpr ⟨ji,mem_univ j⟩))
    have eq : m univ = u := by ext i; simp [m]
    exact eq ▸ step univ
  exact (move p (fun i => mem_union_left _ (mem_image_of_mem (Subtype.val ∘ p)
    (mem_univ i)))).trans (move q (fun i => mem_union_right _
      (mem_image_of_mem (Subtype.val ∘ q) (mem_univ i)))).symm

#print axioms failed_move
end KiwiLean.P25a
