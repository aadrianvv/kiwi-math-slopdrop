import KiwiLean.P6b.TwoPartSegments
import KiwiLean.P6b.IsolateOrientation

/-! The orientation dichotomy follows from the actual sparse cross
comparisons and per-isolate mixed degree. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V : Type} [PartialOrder V] [DecidableEq V] {m j q D E : ℕ}

theorem separated_of_sparse (e : Core m j ⊕ Fin q ≃ V) (hc : SparseChains e D)
    (hm : 2*D+E < m) (hj : 2*D+E < j)
    (he : ∀ i, (univ.filter (fun x ↦ ¬baseMap e x < returned e i ∧
      ¬returned e i < baseMap e x)).card ≤ E) : Separated e := by
  let L : Fin m ↪ V := ⟨fun a ↦ baseMap e (.inl a),hc.left.injective⟩
  let R : Fin j ↪ V := ⟨fun b ↦ baseMap e (.inr b),hc.right.injective⟩
  let A := univ.map L
  let B := univ.map R
  have ha : 2*D+E < A.card := by simpa [A] using hm
  have hb : 2*D+E < B.card := by simpa [B] using hj
  have hcov (x : Core m j) : baseMap e x ∈ A ∪ B := by
    rcases x with a|b
    · exact mem_union_left _ (mem_map.mpr ⟨a,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨b,mem_univ _,rfl⟩)
  intro i
  have h₁ (x) (hx : x ∈ A) : (B.filter (fun y ↦ x < y)).card ≤ D := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    unfold B
    rw [filter_map,card_map]
    exact hc.lr₂ a
  have h₂ (x) (hx : x ∈ B) : (A.filter (fun y ↦ x < y)).card ≤ D := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hx
    unfold A
    rw [filter_map,card_map]
    exact hc.rl₂ b
  have h₃ (x) (hx : x ∈ A) : (B.filter (fun y ↦ y < x)).card ≤ D := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    unfold B
    rw [filter_map,card_map]
    exact hc.rl₁ a
  have h₄ (x) (hx : x ∈ B) : (A.filter (fun y ↦ y < x)).card ≤ D := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hx
    unfold A
    rw [filter_map,card_map]
    exact hc.lr₁ b
  have h₅ : (A.filter (fun y ↦ ¬y < returned e i ∧ ¬returned e i < y)).card ≤ E := by
    unfold A
    rw [filter_map,card_map]
    refine le_trans ?_ (he i)
    exact card_le_card_of_injOn Sum.inl (fun _ hx ↦
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Sum.inl_injective.injOn
  have h₆ : (B.filter (fun y ↦ ¬y < returned e i ∧ ¬returned e i < y)).card ≤ E := by
    unfold B
    rw [filter_map,card_map]
    refine le_trans ?_ (he i)
    exact card_le_card_of_injOn Sum.inr (fun _ hx ↦
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Sum.inr_injective.injOn
  exact (isolate_orientation A B (returned e i) ha hb h₁ h₂ h₃ h₄ h₅ h₆).imp
    (fun h x ↦ h _ (hcov x)) (fun h x ↦ h _ (hcov x))

#print axioms separated_of_sparse
end
end KiwiLean.P6b.TwoPart
