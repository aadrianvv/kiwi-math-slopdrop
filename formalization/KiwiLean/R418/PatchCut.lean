import KiwiLean.R418.PersistentComponent

/-! R418 §3, the cut-deletion input needed in §5. For transfer one needs only
finitely many exceptions, not the stronger one-point estimate of the cut
theorem. The finite-exception statement follows directly from the definition
of persistent failure and endless indiscernible triviality. -/
namespace KiwiLean.R418

open Finset
variable {α ι : Type*} [LinearOrder ι]
variable {G : Subgroup (Equiv.Perm α)}

/-- The exact finite-parameter instance of Braunfeld–Laskowski's endless
indiscernible triviality used here. Every cofinite restriction of an endless
dense index order remains endless. No model-theoretic theorem is assumed as
a new Lean axiom: this is a named hypothesis. -/
def CofiniteIndiscernibleTriviality (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Prop :=
  ∀ (E : Finset ι) (D : Finset α),
    (∀ a ∈ D, OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ {a}) →
      OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ D

/-- Deleting a finite set suffices simultaneously over a finite exterior.
This establishes the deletion premise required by `persistent_patch_transfers`. -/
theorem finite_exterior_deletion (I : ι → α) (triv : CofiniteIndiscernibleTriviality G I)
    (D : Finset α) (outside : ∀ a ∈ D, a ∉ PersistentPatch G I) :
    ∃ E : Finset ι, OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ D := by
  classical
  have pick (a : D) : ∃ E : Finset ι, OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ {a.val} := by
    by_contra! h
    exact outside a.val a.property h
  choose E hE using pick
  let U := D.attach.biUnion E
  refine ⟨U, triv U D ?_⟩
  intro a ha
  have sub : E ⟨a,ha⟩ ⊆ U := subset_biUnion_of_mem E (D.mem_attach ⟨a,ha⟩)
  exact (hE ⟨a,ha⟩).mono (fun j hj hje => hj (sub hje))

/-- The reachability-class compression theorem stated with finite-exterior
deletion derived rather than required. The contact and local-palette bounds
remain separate substantive inputs (manuscript Lemmas 2 and 1). -/
theorem compresses_of_triviality_contact (F : Set (ι ↪ α))
    (invariant : ∀ (I : ι ↪ α), I ∈ F → ∀ g ∈ G, I.trans g.toEmbedding ∈ F)
    (triv : ∀ I ∈ F, CofiniteIndiscernibleTriviality G (I : ι → α))
    (contact : ∀ I ∈ F, ∀ J ∈ F,
      (PersistentPatch G (I : ι → α) ∩ PersistentPatch G (J : ι → α)).Nonempty →
        (I ⁻¹' PersistentPatch G (J : ι → α)).Infinite ∨
        (J ⁻¹' PersistentPatch G (I : ι → α)).Infinite)
    (K : ℕ → ℕ) (bound : ∀ I ∈ F, ∀ n, PatchBound G (PersistentPatch G (I : ι → α)) n (K n))
    {I₀ : ι ↪ α} (hI₀ : I₀ ∈ F) {r : α} (hr : r ∈ PersistentPatch G (I₀ : ι → α)) :
    CompressesInto G (SeqPatches G F)
      {v | Relation.ReflTransGen (CommonPatch (SeqPatches G F)) r v} :=
  compresses_of_persistent_contact F invariant
    (fun I hi => finite_exterior_deletion I (triv I hi)) contact K bound hI₀ hr

end KiwiLean.R418
