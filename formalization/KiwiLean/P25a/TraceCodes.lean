import KiwiLean.P25a.FormulaRegions

/-! R407. Remove the sample points from each terminal region by adding
them to its guard. The uniform row codes may be compared simultaneously
for every mask. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

universe u
variable {α : Type u} {G : GroupOn α} {k : ℕ} {σ τ : Type}
    {X : Set α} {W : Finset α}

theorem SmallRegion.remove (h : SmallRegion G k W X) (cl : Closed G) :
    Guarded G (k+k) (X \ (W : Set α)) := by
  classical
  obtain ⟨small,F,hf,p⟩ := h
  let E := F ∪ side W X
  refine ⟨E,(card_union_le ..).trans (Nat.add_le_add hf small),?_⟩
  intro V D g hg u v off
  have move : g ∈ residual (guard G F) := residual_mono (K := guard G E) (G := guard G F) (cl.fix _) (fun _ hw =>
    ⟨hw.1,fun t ht => hw.2 t (mem_union_left _ ht)⟩) hg
  have fix (t) (ht : t ∈ side W X) : g t = t :=
    (residual_le (cl.fix _) hg).2 t (mem_union_right _ ht)
  let A := V ∪ side W X
  have i : ∀ t ∈ A, t ∈ X := fun t ht => (mem_union.mp ht).elim
    (fun m => (u t m).1) (fun m => (mem_side.mp m).2)
  have j : ∀ t ∈ A, g t ∈ X := fun t ht => (mem_union.mp ht).elim
    (fun m => (v t m).1) (fun m => by rw [fix t m]; exact (mem_side.mp m).2)
  obtain ⟨f,hf,d,e⟩ := p A (side D Xᶜ) g move i j (fun _ ht => (mem_side.mp ht).2)
  refine ⟨f,hf,fun t ht => d t (mem_union_left _ ht),fun t ht => ?_⟩
  by_cases tx : t ∈ X
  · have m : t ∈ side W X := mem_side.mpr
      ⟨Classical.byContradiction fun no => off t ht ⟨tx,no⟩,tx⟩
    exact (d t (mem_union_right _ m)).trans (fix t m)
  exact e t (mem_side.mpr ⟨ht,tx⟩)

theorem Rectangular.uniform [Fintype σ] {R : (σ → α) → Prop} (r : Rectangular G k R) :
    ∃ (γ : Type u) (_ : Finite γ), ∀ X, Guarded G k X → ∀ s,
      ∃ c : (σ → α) → γ, ∀ x x' y, InPart X s x → InPart X s x' → OutPart X s y →
        c x = c x' → (R (joinAt s x y) ↔ R (joinAt s x' y)) := by
  classical
  choose A fin good using r
  let _ : ∀ s, Finite (A s) := fin
  refine ⟨Σ s, A s,inferInstance,fun Y h s => ?_⟩
  obtain ⟨c,m⟩ := good s Y h
  exact ⟨fun x => ⟨s,c x⟩,fun x x' y u v w e =>
    m x x' y u v w (eq_of_heq (Sigma.mk.inj e).2)⟩

theorem Rectangular.trace [Nonempty α] [Fintype σ] [Fintype τ] {R : (σ ⊕ τ → α) → Prop}
    (r : Rectangular G k R) :
    ∃ (γ : Type u) (_ : Finite γ), ∀ X, Guarded G k X → ∀ s,
      ∃ c : (τ → α) → γ, ∀ x x' y (z : σ → α), InPart X s x → InPart X s x' →
        OutPart X s y → (∀ i, z i ∉ X) → c x = c x' →
        (R (Sum.elim z (joinAt s x y)) ↔ R (Sum.elim z (joinAt s x' y))) := by
  classical
  obtain ⟨γ,_,codes⟩ := r.uniform
  refine ⟨γ,inferInstance,fun Y h s => ?_⟩
  let mask : σ ⊕ τ → Bool := Sum.elim (fun _ => false) s
  let tuple (x : τ → α) := Sum.elim (fun _ : σ => Classical.arbitrary α) x
  obtain ⟨c,ok⟩ := codes Y h mask
  refine ⟨c ∘ tuple,fun x x' y z u v w out e => ?_⟩
  have inside (t) (m : InPart Y s t) : InPart Y mask (tuple t) := by
    rintro (i|i) hm
    · cases hm
    · exact m i hm
  have outside : OutPart Y mask (Sum.elim z y) := by
    rintro (i|i) hm
    · exact out i
    · exact w i hm
  have eq (t) : joinAt mask (tuple t) (Sum.elim z y) = Sum.elim z (joinAt s t y) := by
    funext i; rcases i with i|i <;> rfl
  have m := ok _ _ _ (inside _ u) (inside _ v) outside e
  rwa [eq,eq] at m

#print axioms Rectangular.trace
end KiwiLean.P25a
