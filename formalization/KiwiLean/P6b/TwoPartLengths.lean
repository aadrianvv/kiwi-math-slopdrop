import KiwiLean.P6b.TwoPartPlacements
import KiwiLean.P6b.TwoPartBurden

/-! Exact identification of the mixed deficit in a three-chain cover
with the total length of its incomparable segments. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Extremes Finset
open scoped Classical
noncomputable section

variable {V : Type} [PartialOrder V] {m j q D : ℕ}

theorem mixed_lengths (e : Core m j ⊕ Fin q ≃ V) :
    (mixedEdges (compGraph V)ᶜ e).card = ∑ z, lengthAt e z := by
  let P := fun i x ↦ (compGraph V)ᶜ.Adj (returned e i) (baseMap e x)
  have he (i : Fin q) (x : Core m j) : P i x ↔
      ¬baseMap e x < returned e i ∧ ¬returned e i < baseMap e x := by
    have hne : returned e i ≠ baseMap e x := fun h ↦
      Sum.inr_ne_inl (e.injective h)
    simp only [P,SimpleGraph.compl_adj,compGraph_adj]
    tauto
  have H (i : Fin q) (b : Bool) : lengthAt e (i,b) =
      ∑ x, if owner x = b ∧ P i x then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext x
    simp [segment,he]
  have hcard : (mixedEdges (compGraph V)ᶜ e).card =
      ∑ z : Fin q × Core m j, if P z.1 z.2 then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext z
    simp [mixedEdges,P]
  rw [hcard,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool,H,H,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  cases owner x <;> simp

theorem owner_small (m j : ℕ) :
    (colorPart (owner (m := m) (j := j)) true).card = j := by
  have H : colorPart (owner (m := m) (j := j)) true =
      univ.image (fun x : Fin j ↦ (Sum.inr x : Core m j)) := by
    ext x
    unfold colorPart
    apply Iff.trans (b := owner x = true)
    · have h := @Finset.mem_filter (Core m j) (fun v ↦ owner v = true)
          (fun v ↦ Classical.propDecidable _) univ x
      exact ⟨fun hx ↦ (h.mp hx).2,fun hx ↦ h.mpr ⟨mem_univ _,hx⟩⟩
    · rw [Finset.mem_image]
      cases x <;> simp [owner]
  rw [H,card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]

theorem segment_burden [Fintype V] [DecidableEq V] [Nonempty V] {p : ℝ}
    (e : Core m j ⊕ Fin q ≃ V) (hc : SparseChains e D)
    (hi : StrictMono (returned e))
    (hcomp : (comparisons V:ℝ) ≤ p*((Fintype.card V).choose 2:ℝ)) :
    burden p (Fintype.card V) q j ≤ ∑ z, lengthAt e z := by
  have hd : density (compGraph V)ᶜ ≤ cap p (Fintype.card V) := by
    rw [compl_density,cap]
    rw [Nat.cast_choose_two] at hcomp
    field_simp
    linarith only [hcomp]
  have hnon {x y : V} (h : x ≤ y ∨ y ≤ x) : ¬(compGraph V)ᶜ.Adj x y := by
    intro ha
    obtain ⟨hne,hbad⟩ := ((compGraph V).compl_adj x y).mp ha
    exact hbad (h.imp (fun hx ↦ hx.lt_of_ne hne) (fun hy ↦ hy.lt_of_ne hne.symm))
  have ha (u v : Fin q) : ¬(compGraph V)ᶜ.Adj (returned e u) (returned e v) :=
    hnon ((le_total u v).imp (fun h ↦ hi.monotone h) (fun h ↦ hi.monotone h))
  have hh := mixed_burden (compGraph V)ᶜ e owner hd
    (fun _ _ h ↦ hnon (owner_total e hc h)) ha
  rwa [owner_small,Fintype.card_fin,mixed_lengths] at hh

#print axioms mixed_lengths
#print axioms segment_burden
end
end KiwiLean.P6b.TwoPart
