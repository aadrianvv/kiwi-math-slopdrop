import KiwiLean.R418.ComponentPalette

/-! Connect the persistent patches, rather than a family satisfying an
unproved transfer axiom, directly to the two exterior colour bounds (5). -/
namespace KiwiLean.R418

open Finset
variable {α ι : Type*} [LinearOrder ι]
variable {G : Subgroup (Equiv.Perm α)}

/-- Simultaneous conjugation of tuple and marked singleton. -/
private lemma match_translate {γ : Type*} {D : Finset α} {x y : γ → α}
    (g : Equiv.Perm α) (hg : g ∈ G) (h : MatchOrbit G D x y) :
    MatchOrbit G (D.map g.toEmbedding) (g ∘ x) (g ∘ y) := by
  obtain ⟨k,hk,hfix,he⟩ := h
  refine ⟨g*(k*g⁻¹),G.mul_mem hg (G.mul_mem hk (G.inv_mem hg)),?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    change g (k (g.symm (g z))) = g z
    rw [g.symm_apply_apply,hfix z hz]
  · intro j
    change g (k (g.symm (g (x j)))) = g (y j)
    rw [g.symm_apply_apply,he j]

/-- Equivariance of a persistent patch is a theorem for the orbit-theoretic
definition, not a premise about an arbitrary set system. -/
theorem persistent_image (I : ι ↪ α) (g : Equiv.Perm α) (hg : g ∈ G) :
    g '' PersistentPatch G (I : ι → α) = PersistentPatch G ((I.trans g.toEmbedding : ι ↪ α) : ι → α) := by
  classical
  have tr (J : Set ι) (I' : ι → α) (y : α) (g' : Equiv.Perm α) (hg' : g' ∈ G)
      (h : OrbitIndiscernibleOn G I' J {y}) :
      OrbitIndiscernibleOn G (g' ∘ I') J {g' y} := by
    intro n p q hp hq
    simpa only [Finset.map_singleton,Equiv.toEmbedding_apply,Function.comp_def] using match_translate g' hg' (h n p q hp hq)
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩ E hh
    have H := tr (↑E : Set ι)ᶜ (g ∘ I) (g y) g.symm (G.inv_mem hg) hh
    apply hy E
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using H
  · intro hz
    refine ⟨g.symm z,?_,g.apply_symm_apply _⟩
    intro E hE
    apply hz E
    simpa only [Function.Embedding.coe_trans,Equiv.coe_toEmbedding,Equiv.apply_symm_apply] using tr (↑E : Set ι)ᶜ I (g.symm z) g hg hE

/-- All patches from the selected family of indiscernible singleton sequences. -/
def SeqPatches (G : Subgroup (Equiv.Perm α)) (F : Set (ι ↪ α)) : Set (Set α) :=
  (fun I : ι ↪ α => PersistentPatch G (I : ι → α)) '' F

/-- With the cut-deletion statement, directed infinite contact, and
Lemma 1's patch bounds as hypotheses, obtain the actual compression statement
for a component of the persistent-patch partition. No pairwise transfer
hypothesis is taken from the caller. -/
theorem compresses_of_persistent_contact (F : Set (ι ↪ α))
    (invariant : ∀ (I : ι ↪ α), I ∈ F → ∀ g ∈ G, I.trans g.toEmbedding ∈ F)
    (remove : ∀ I ∈ F, ∀ D : Finset α, (∀ a ∈ D, a ∉ PersistentPatch G (I : ι → α)) →
      ∃ E : Finset ι, OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ D)
    (contact : ∀ I ∈ F, ∀ J ∈ F,
      (PersistentPatch G (I : ι → α) ∩ PersistentPatch G (J : ι → α)).Nonempty →
        (I ⁻¹' PersistentPatch G (J : ι → α)).Infinite ∨
        (J ⁻¹' PersistentPatch G (I : ι → α)).Infinite)
    (K : ℕ → ℕ) (bound : ∀ I ∈ F, ∀ n, PatchBound G (PersistentPatch G (I : ι → α)) n (K n))
    {I₀ : ι ↪ α} (hI₀ : I₀ ∈ F) {r : α} (hr : r ∈ PersistentPatch G (I₀ : ι → α)) :
    CompressesInto G (SeqPatches G F)
      {v | Relation.ReflTransGen (CommonPatch (SeqPatches G F)) r v} := by
  let patches := SeqPatches G F
  have hinv : ∀ g ∈ G, ∀ P ∈ patches, g '' P ∈ patches := by
    rintro g hg _ ⟨I,hI,rfl⟩
    exact ⟨I.trans g.toEmbedding,invariant I hI g hg,(persistent_image I g hg).symm⟩
  have ht : ∀ S T, S ∈ patches → T ∈ patches → (S ∩ T).Nonempty →
        Transfers G S T ∨ Transfers G T S := by
    rintro _ _ ⟨I,hI,rfl⟩ ⟨J,hJ,rfl⟩ hi
    rcases contact I hI J hJ hi with left | right
    · exact Or.inl (persistent_patch_transfers I _ (remove I hI) K (bound J hJ) left)
    · exact Or.inr (persistent_patch_transfers J _ (remove J hJ) K (bound I hI) right)
  intro U D hU hD
  exact component_compression G patches hinv ht ⟨I₀,hI₀,rfl⟩ hr U D hU hD

end KiwiLean.R418
