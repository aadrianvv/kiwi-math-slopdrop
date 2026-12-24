import KiwiLean.P25b.RankImage

/-! R408 §§4 and 6. Uniform initial split at all arities from the
two finite-orbit properties. The palettes and the single online
level assignment are chosen before the tree or its root unit. -/
noncomputable section
namespace KiwiLean.P25b.Normalize
open Forward
open scoped Classical
set_option autoImplicit false

variable {C : ℕ → Type*} [∀ n, Finite (C n)] {U I O L : Type*} [Group U] [Finite I]
    {φ : U →* Transfers C}

def orbitScale (φ : U →* Transfers C) (D : Finset (Transfers C)) : Scale (Transfers C) :=
  Transfers.scale φ (fun x => ∃ u, x * φ u ∈ D) D (fun _ h => h)

/-- The input conditions are finite lists of representatives up to
independent child units for operations and bottom units for paths. -/
theorem uniform (B : Inputs φ O I) (D : Finset (Transfers C)) (ops : Finset O) :
    ∃ (P : Finset O) (Q : Finset (Transfers C))
      (F : Restricted (Q : Set (Transfers C))),
    ∀ t : Raw U I O L, B.Admissible (orbitScale φ D) ops t →
      ∀ u, ∃ t', B.Rebase u t t' ∧ Inputs.Uses P t' ∧
      ∀ (p : Path (Transfers C)) n, B.Walk p t' 0 n → (∀ j, j ≤ n → p.seg j j = 1) →
        (∀ s e, s ≤ e → e ≤ n → p.seg s e ∈ Q) ∧
        ∀ s e, e ≤ n → Absorbs p (F.level p) s e := by
  obtain ⟨P,Q,build⟩ := B.normalize (L := L) (orbitScale φ D) D (fun _ h => h) ops
  let _ : ∀ i, Finite (Function.End (C i)) := fun i =>
    inferInstanceAs (Finite (C i → C i))
  have splitQ : Nonempty (Restricted (Q : Set (Transfers C))) := by
    have eq : (Q : Set (Transfers C)) = Set.range (fun x : ↥Q => x.val) := by
      ext x
      exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.property⟩
    rw [eq]
    exact ⟨tested _⟩
  obtain ⟨F⟩ := splitQ
  refine ⟨P,Q,F,?_⟩
  intro t ad u
  obtain ⟨out,rb,uses,paths⟩ := build t ad u
  refine ⟨out,rb,uses,?_⟩
  intro p n walk unit
  have values := paths p n walk unit
  exact ⟨values,fun s e en => F.sound p s e (fun i j _ ij je => values i j ij.le (je.trans en))⟩

#print axioms uniform
end KiwiLean.P25b.Normalize
