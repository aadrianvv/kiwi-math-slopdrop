import KiwiLean.R418.ContactFibres

/-!
# Testing a contact on arbitrary infinite subrows

If y contacts a, over y and a the remaining entries are still freely
permutable. Thus any witness to the contact can use auxiliary entries
from any prescribed infinite part of the row.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset StronglyMinimalAction

variable {α : Type*} [Infinite α] {G : Subgroup (Equiv.Perm α)}
    {A B : Set α} {a b y : α}

theorem Tame.contact_test (H : Tame G) (row : Row G A) (hy : y ∈ fibre G A a)
    (hb : b ∈ A) (ne : b ≠ a) (sub : B ⊆ A) (large : B.Infinite) :
    ∃ D : Finset α, (∀ t ∈ D, t ∈ B) ∧
      ∀ g : G, Fixes G D g → g.val y = y → g.val a ≠ b := by
  classical
  by_contra! no
  let T := A \ {a}
  let U := B \ {a}
  let _ : Infinite U := (large.sdiff (Set.finite_singleton _)).to_subtype
  let _ : Infinite T := (row.large.sdiff (Set.finite_singleton _)).to_subtype
  have rest : SetIndiscernible G T {y,a} := by
    apply finite_rate_joint_set_indiscernibility G T H.oligo H.low
      (row.ind.weaken Set.sdiff_subset)
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hy.2.2
    · rw [mem_singleton.mp hz]
      exact (row.self hy.1).2.2
  have replace {n : ℕ} (p : Fin n ↪ A) : ∃ q : Fin n ↪ T,
      MatchOrbit G {y} (Subtype.val ∘ p) (Subtype.val ∘ q) := by
    let V := (univ.image (fun i => (p i).val)).erase a
    have inT (t : V) : t.val ∈ T := by
      obtain ⟨ta,mem⟩ := mem_erase.mp t.property
      obtain ⟨i,_,e⟩ := mem_image.mp mem
      exact ⟨e ▸ (p i).property,ta⟩
    let i : V ↪ T := ⟨fun t => ⟨t.val,inT t⟩,
      fun _ _ e => Subtype.ext (congrArg (fun z : T => z.val) e)⟩
    let j : V ↪ U := (Fintype.equivFin V).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding U))
    let k : U ↪ T := ⟨fun t => ⟨t.val,sub t.property.1,t.property.2⟩,
      fun _ _ e => Subtype.ext (congrArg (fun z : T => z.val) e)⟩
    obtain ⟨f,hf,ff,mv⟩ := set_indisc_index rest i (j.trans k)
    let D := univ.image fun t : V => (j t).val
    have inB : ∀ t ∈ D, t ∈ B := by
      intro t ht
      obtain ⟨s,_,rfl⟩ := mem_image.mp ht
      exact (j s).property.1
    obtain ⟨g,fg,gy,ga⟩ := no D inB
    let u : G := g * (⟨f,hf⟩ : G)
    have hit (s : Fin n) : u.val (p s).val ∈ T := by
      change g.val (f (p s).val) ∈ T
      by_cases eq : (p s).val = a
      · rw [eq,ff _ (mem_insert_of_mem (mem_singleton_self _)),ga]
        exact ⟨hb,ne⟩
      · let t : V := ⟨(p s).val,mem_erase.mpr ⟨eq,mem_image_of_mem _ (mem_univ s)⟩⟩
        have mt : f (p s).val = (j t).val := mv t
        rw [mt,fg _ (mem_image_of_mem _ (mem_univ t))]
        exact (k (j t)).property
    let q : Fin n ↪ T := ⟨fun s => ⟨_,hit s⟩,fun s t h =>
      p.injective (Subtype.ext (u.val.injective (congrArg (fun z : T => z.val) h)))⟩
    refine ⟨q,u.val,u.property,?_,fun _ => rfl⟩
    intro z hz
    change g.val (f z) = z
    rw [mem_singleton.mp hz,ff _ (mem_insert_self _ _),gy]
  apply hy.2.1
  intro n p q
  obtain ⟨u,hu⟩ := replace p
  obtain ⟨v,hv⟩ := replace q
  exact hu.trans ((hy.2.2 n u v).trans hv.symm)

#print axioms Tame.contact_test

end KiwiLean.R418.CanonicalLayers
