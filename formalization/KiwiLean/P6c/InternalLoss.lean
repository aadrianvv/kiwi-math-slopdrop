import KiwiLean.P6c.SectorSum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Rev

/-! Internal comparison loss via ranks. The disjoint event used below is
all centers first, with one prescribed comparison in the wrong order. -/
namespace KiwiLean.P6c
noncomputable section

/-- At least half the injected witnesses are blocked if swapping a pair
always blocks one of the two, and no good object is blocked. -/
private theorem half_blocked {S X T : Type} [Finite T]
    (f : S → T) (hf : Function.Injective f)
    (g : X → T) (hg : Function.Injective g)
    (sw : X → X) (hs : Function.Involutive sw)
    (bad : T → Prop) (hgood : ∀ s, ¬bad (f s))
    (hbad : ∀ x, bad (g x) ∨ bad (g (sw x))) :
    2 * Nat.card S + Nat.card X ≤ 2 * Nat.card T := by
  classical
  let R := {t : T // bad t}
  let G := {t : T // ¬bad t}
  have hpart : Nat.card R + Nat.card G = Nat.card T := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl bad)
  have h₁ : Nat.card S ≤ Nat.card G :=
    Nat.card_le_card_of_injective (fun s ↦ (⟨f s,hgood s⟩ : G))
      (fun _ _ h ↦ hf (congrArg Subtype.val h))
  let send (x : X) : R ⊕ R := if h : bad (g x) then .inl ⟨g x,h⟩
    else .inr ⟨g (sw x),(hbad x).resolve_left h⟩
  have hi : Function.Injective send := by
    intro x y he
    dsimp only [send] at he
    split at he <;> split at he
    · exact hg (congrArg Subtype.val (Sum.inl.inj he))
    · contradiction
    · contradiction
    · exact hs.injective (hg (congrArg Subtype.val (Sum.inr.inj he)))
  have h₂ := Nat.card_le_card_of_injective send hi
  rw [Nat.card_sum] at h₂
  omega

variable {A B V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype V] [DecidableEq V] [PartialOrder V]

private theorem flip_rank_twice (x y : A) (z : RankOrder A) :
    rearrangeRanks (rearrangeRanks z x y) x y = z := by
  ext a
  simp [rearrangeRanks]

/-- Every pair of internal permutations yields a distinct relaxed ranking
by putting the entire first block before the second. -/
private def bothBlocks (N : B → Finset A) (z : RankOrder A × RankOrder B) : incidentRanks N :=
  let c : Fin (Fintype.card A + Fintype.card B) ≃ Fin (Fintype.card (B ⊕ A)) :=
    finCongr (by rw [Fintype.card_sum,Nat.add_comm])
  ⟨(Equiv.sumComm B A).trans (((Equiv.sumCongr z.1 z.2).trans finSumFinEquiv).trans c),by
    intro b a _
    change (z.1 a).val ≤ Fintype.card A + (z.2 b).val
    exact (z.1 a).isLt.le.trans (Nat.le_add_right _ _)⟩

omit [DecidableEq A] [DecidableEq B] in
private theorem bothBlocks_injective (N : B → Finset A) : Function.Injective (bothBlocks N) := by
  intro z w h
  apply Prod.ext
  · apply Equiv.ext
    intro a
    apply Fin.ext
    exact congrArg (fun t : incidentRanks N ↦ (t.val (.inr a)).val) h
  · apply Equiv.ext
    intro b
    apply Fin.ext
    exact Nat.add_left_cancel (show Fintype.card A + (z.2 b).val =
        Fintype.card A + (w.2 b).val from
      congrArg (fun t : incidentRanks N ↦ (t.val (.inl b)).val) h)

/-- One orientation, centers first. Cross comparisons need not be exhaustive. -/
theorem bottom_internal_loss (e : (A ⊕ B) ≃ V) (N : B → Finset A)
    (hN : ∀ b, ∀ a ∈ N b, e (.inl a) ≤ e (.inr b))
    (h : (∃ x y, e (.inl x) < e (.inl y)) ∨ (∃ x y, e (.inr x) < e (.inr y))) :
    2 * KiwiLean.P6a.extensions V + (Fintype.card A).factorial * (Fintype.card B).factorial ≤
      2 * layerExtensionCount N := by
  classical
  let S := {r : RankOrder V // StrictMono r}
  let X := RankOrder A × RankOrder B
  let T := incidentRanks N
  let _ : Finite T := by unfold T incidentRanks; infer_instance
  let d : (B ⊕ A) ≃ V := (Equiv.sumComm B A).trans e
  let J : RankOrder V ≃ RankOrder (B ⊕ A) :=
    Equiv.equivCongr d.symm (finCongr (Fintype.card_congr d.symm))
  let f (s : S) : T := ⟨J s.val,by
    intro b a ha
    change (s.val (e (.inl a))).val ≤ (s.val (e (.inr b))).val
    exact s.property.monotone (hN b a ha)⟩
  have hf : Function.Injective f := by
    intro s t hst
    exact Subtype.ext (J.injective (congrArg (fun t : T ↦ t.val) hst))
  have hX : Nat.card X = (Fintype.card A).factorial * (Fintype.card B).factorial := by
    dsimp only [X]
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := RankOrder A),
      Nat.card_eq_fintype_card (α := RankOrder B),
      Fintype.card_equiv (Fintype.equivFin A),Fintype.card_equiv (Fintype.equivFin B)]
  have hS : Nat.card S = KiwiLean.P6a.extensions V := rankExtension_card
  have hT : Nat.card T = layerExtensionCount N := incidentRanks_eq_layerExtensionCount N
  rw [← hX,← hS,← hT]
  rcases h with ⟨x,y,hxy⟩ | ⟨x,y,hxy⟩
  · let sw (z : X) : X := (rearrangeRanks z.1 x y,z.2)
    have hs : Function.Involutive sw := fun z ↦ Prod.ext (flip_rank_twice x y z.1) rfl
    let bad (t : T) := t.val (.inr y) ≤ t.val (.inr x)
    refine half_blocked f hf (bothBlocks N) (bothBlocks_injective N) sw hs bad ?_ ?_
    · intro s hb
      exact (s.property hxy).not_ge hb
    · intro z
      change (z.1 y).val ≤ (z.1 x).val ∨
        (z.1 (Equiv.swap x y y)).val ≤ (z.1 (Equiv.swap x y x)).val
      rw [Equiv.swap_apply_right,Equiv.swap_apply_left]
      exact le_total _ _
  · let sw (z : X) : X := (z.1,rearrangeRanks z.2 x y)
    have hs : Function.Involutive sw := fun z ↦ Prod.ext rfl (flip_rank_twice x y z.2)
    let bad (t : T) := t.val (.inl y) ≤ t.val (.inl x)
    refine half_blocked f hf (bothBlocks N) (bothBlocks_injective N) sw hs bad ?_ ?_
    · intro s hb
      exact (s.property hxy).not_ge hb
    · intro z
      change Fintype.card A + (z.2 y).val ≤ Fintype.card A + (z.2 x).val ∨
        Fintype.card A + (z.2 (Equiv.swap x y y)).val ≤
        Fintype.card A + (z.2 (Equiv.swap x y x)).val
      rw [Equiv.swap_apply_right,Equiv.swap_apply_left]
      exact le_total _ _

/-- Reverse every rank to transfer actual extensions through order duality. -/
theorem orientation_dual_count (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] :
    KiwiLean.P6a.extensions Vᵒᵈ = KiwiLean.P6a.extensions V := by
  let J : RankOrder V ≃ RankOrder Vᵒᵈ := Equiv.equivCongr OrderDual.toDual Fin.revPerm
  have h (g : RankOrder V) : StrictMono g ↔ StrictMono (J g) := by
    constructor
    · intro hg x y hxy
      exact Fin.rev_lt_rev.mpr (hg (show OrderDual.ofDual y < OrderDual.ofDual x from hxy))
    · intro hg x y hxy
      apply Fin.rev_lt_rev.mp
      exact hg (show OrderDual.toDual y < OrderDual.toDual x from hxy)
  rw [← rankExtension_card (V := V),← rankExtension_card (V := Vᵒᵈ)]
  exact (Nat.card_congr (J.subtypeEquiv h)).symm

/-- A same-orientation internal comparison, in either block, costs at
least half the exact all-centers-first mass. No size hypothesis is needed. -/
theorem same_orientation_internal_loss (e : (A ⊕ B) ≃ V) (N : B → Finset A)
    (hN : (∀ b, ∀ a ∈ N b, e (.inl a) ≤ e (.inr b)) ∨
          (∀ b, ∀ a ∈ N b, e (.inr b) ≤ e (.inl a)))
    (h : (∃ x y, e (.inl x) < e (.inl y)) ∨ (∃ x y, e (.inr x) < e (.inr y))) :
    2 * KiwiLean.P6a.extensions V + (Fintype.card A).factorial * (Fintype.card B).factorial ≤
      2 * layerExtensionCount N := by
  rcases hN with hN | hN
  · exact bottom_internal_loss e N hN h
  · rw [← orientation_dual_count V]
    refine bottom_internal_loss (V := Vᵒᵈ) (e.trans OrderDual.toDual) N
      (fun b a ha ↦ hN b a ha) ?_
    rcases h with ⟨x,y,hxy⟩ | ⟨x,y,hxy⟩
    · exact Or.inl ⟨y,x,hxy⟩
    · exact Or.inr ⟨y,x,hxy⟩

#print axioms same_orientation_internal_loss
end
end KiwiLean.P6c
