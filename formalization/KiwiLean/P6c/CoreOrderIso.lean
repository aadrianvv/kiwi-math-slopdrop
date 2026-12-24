import KiwiLean.P6c.CoreClean

/-! A clean core gives a literal order isomorphism, not just equality
of extension counts. The equivalence on vertices is the core partition. -/
namespace KiwiLean.P6c.Structure
noncomputable section

private theorem clean_bottom_iso {A B V : Type} [PartialOrder V]
    (e : (A ⊕ B) ≃ V) (N : B → Finset A)
    (hl : ∀ b, ∀ a ∈ N b, e (.inl a) ≤ e (.inr b))
    (hc : ∀ b a, e (.inl a) < e (.inr b) ∨ e (.inr b) < e (.inl a) → a ∈ N b)
    (ha : ∀ x y, ¬e (.inl x) < e (.inl y))
    (hb : ∀ x y, ¬e (.inr x) < e (.inr y)) :
    letI := layerOrder N
    Nonempty (V ≃o (A ⊕ B)) := by
  let _ : PartialOrder (A ⊕ B) := layerOrder N
  have he : ∀ x y, e x ≤ e y ↔ x ≤ y := by
    rintro (a | b) (a' | b')
    · change e (.inl a) ≤ e (.inl a') ↔ a = a'
      constructor
      · intro h
        exact Sum.inl.inj (e.injective ((lt_or_eq_of_le h).resolve_left (ha a a')))
      · rintro rfl
        exact le_rfl
    · change e (.inl a) ≤ e (.inr b') ↔ a ∈ N b'
      constructor
      · intro h
        have h' := lt_of_le_of_ne h (fun hh ↦ Sum.inl_ne_inr (e.injective hh))
        exact hc b' a (Or.inl h')
      · exact hl b' a
    · change e (.inr b) ≤ e (.inl a') ↔ False
      apply iff_false_intro
      intro h
      have h' := lt_of_le_of_ne h (fun hh ↦ Sum.inr_ne_inl (e.injective hh))
      exact h'.not_ge (hl b a' (hc b a' (Or.inr h')))
    · change e (.inr b) ≤ e (.inr b') ↔ b = b'
      constructor
      · intro h
        exact Sum.inr.inj (e.injective ((lt_or_eq_of_le h).resolve_left (hb b b')))
      · rintro rfl
        exact le_rfl
  let F : (A ⊕ B) ≃o V := { toEquiv := e, map_rel_iff' := by intro x y; exact he x y }
  exact ⟨F.symm⟩

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
  {C : Finset V} {r q K : ℕ}

theorem Core.clean_orderIso (H : Core r q K C) (hclean : ¬coreDefect C) :
    Nonempty (@OrderIso V (↥C ⊕ ↥(Cᶜ)) _ (layerOrder (coreIncidence C)).toLE) ∨
    Nonempty (@OrderIso Vᵒᵈ (↥C ⊕ ↥(Cᶜ)) _ (layerOrder (coreIncidence C)).toLE) := by
  have ha (x y : ↥C) : ¬x < y := fun h ↦ hclean (Or.inr (Or.inl ⟨x,y,h⟩))
  have hb (x y : ↥(Cᶜ)) : ¬x < y := fun h ↦ hclean (Or.inr (Or.inr ⟨x,y,h⟩))
  rcases H.clean_sign hclean with hl | hu
  · exact Or.inl (clean_bottom_iso (coreSplit C) (coreIncidence C) hl
      (fun _ _ h ↦ mem_coreIncidence.mpr h) ha hb)
  · exact Or.inr (clean_bottom_iso (V := Vᵒᵈ) ((coreSplit C).trans OrderDual.toDual)
      (coreIncidence C) hu (fun _ _ h ↦ mem_coreIncidence.mpr (Or.symm h))
      (fun x y ↦ ha y x) (fun x y ↦ hb y x))

#print axioms Core.clean_orderIso
end
end KiwiLean.P6c.Structure
