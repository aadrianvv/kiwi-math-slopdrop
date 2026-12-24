import Mathlib.Data.Set.Prod
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Set.Defs
import Lean.Elab.Tactic.Omega

/-! A probability-free form of the literal §8 horizontal bridge geometry.
The walk uses an arbitrary relation on the integer lattice; the triangular
Walk is the exact specialization to the triangular adjacency relation. -/

set_option autoImplicit false

open Set Relation

namespace KiwiLean.R404.Triangular

/-- The inner box of a horizontal endpoint at height zero. -/
def shieldBridgeCore (a : ℤ) (r : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc (a-(r:ℤ)) (a+(r:ℤ)) ×ˢ Set.Icc (-(r:ℤ)) (r:ℤ)

/-- The literal ordinary rectangle used to join two neighboring cores. -/
def shieldBridgeCorridor (a : ℤ) (l : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc a (a+((8*l:ℕ):ℤ)) ×ˢ Set.Icc 0 ((l/4:ℕ):ℤ)

/-- The full join window, with a margin of 2l on each side. -/
def shieldBridgeMargin (a : ℤ) (l : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc (a-2*(l:ℤ)) (a+((8*l:ℕ):ℤ)+2*(l:ℤ)) ×ˢ Set.Icc (-2*(l:ℤ)) (2*(l:ℤ))

abbrev relationWalk
    (r : (ℤ × ℤ) → (ℤ × ℤ) → Prop) (s : Set (ℤ × ℤ)) (x y : ℤ × ℤ) : Prop :=
  x ∈ s ∧ ReflTransGen (fun u v ↦ r u v ∧ v ∈ s) x y

theorem shieldBridgeCorridor_subset_margin (a : ℤ) (l : ℕ) :
    shieldBridgeCorridor a l ⊆ shieldBridgeMargin a l := by
  intro z hz
  have hx₀ : a ≤ z.1 := hz.1.1
  have hx₁ : z.1 ≤ a+((8*l:ℕ):ℤ) := hz.1.2
  have hy₀ : 0 ≤ z.2 := hz.2.1
  have hy₁ : z.2 ≤ ((l/4:ℕ):ℤ) := hz.2.2
  have hd : l/4 ≤ l := Nat.div_le_self l 4
  change (a-2*(l:ℤ) ≤ z.1 ∧ z.1 ≤ a+((8*l:ℕ):ℤ)+2*(l:ℤ)) ∧
    (-2*(l:ℤ) ≤ z.2 ∧ z.2 ≤ 2*(l:ℤ))
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private theorem relationWalk_target
    {r : (ℤ × ℤ) → (ℤ × ℤ) → Prop} {s : Set (ℤ × ℤ)} {x y : ℤ × ℤ}
    (h : relationWalk r s x y) : y ∈ s := by
  rcases h.2 with _ | ⟨_,he⟩
  · exact h.1
  · exact he.2

/-- Crossing the narrow rectangle places its endpoints in the two core
boxes, and the same walk lies in the enlarged literal join window. -/
theorem shieldBridgeWalk_lift
    {r : (ℤ × ℤ) → (ℤ × ℤ) → Prop} {U : Set (ℤ × ℤ)}
    {a : ℤ} {l : ℕ} {x y : ℤ × ℤ}
    (hx : x.1 = a) (hy : y.1 = a+((8*l:ℕ):ℤ))
    (h : relationWalk r (U ∩ shieldBridgeCorridor a l) x y) :
    x ∈ shieldBridgeCore a (l/4) ∧
    y ∈ shieldBridgeCore (a+((8*l:ℕ):ℤ)) (l/4) ∧
    relationWalk r (U ∩ shieldBridgeMargin a l) x y := by
  have hx₀ : 0 ≤ x.2 := h.1.2.2.1
  have hx₁ : x.2 ≤ ((l/4:ℕ):ℤ) := h.1.2.2.2
  have he := relationWalk_target h
  have hy₀ : 0 ≤ y.2 := he.2.2.1
  have hy₁ : y.2 ≤ ((l/4:ℕ):ℤ) := he.2.2.2
  have incl : U ∩ shieldBridgeCorridor a l ⊆ U ∩ shieldBridgeMargin a l := by
    intro z hz
    exact ⟨hz.1, shieldBridgeCorridor_subset_margin a l hz.2⟩
  have nx : x ∈ shieldBridgeCore a (l/4) := by
    change (a-((l/4:ℕ):ℤ) ≤ x.1 ∧ x.1 ≤ a+((l/4:ℕ):ℤ)) ∧
      (-((l/4:ℕ):ℤ) ≤ x.2 ∧ x.2 ≤ ((l/4:ℕ):ℤ))
    exact ⟨⟨by omega,by omega⟩,⟨by omega,hx₁⟩⟩
  have ny : y ∈ shieldBridgeCore (a+((8*l:ℕ):ℤ)) (l/4) := by
    change (a+((8*l:ℕ):ℤ)-((l/4:ℕ):ℤ) ≤ y.1 ∧
      y.1 ≤ a+((8*l:ℕ):ℤ)+((l/4:ℕ):ℤ)) ∧ (-((l/4:ℕ):ℤ) ≤ y.2 ∧ y.2 ≤ ((l/4:ℕ):ℤ))
    exact ⟨⟨by omega,by omega⟩,⟨by omega,hy₁⟩⟩
  exact ⟨nx,ny,incl h.1,ReflTransGen.mono (fun _ _ hp => ⟨hp.1,incl hp.2⟩) x y h.2⟩

#print axioms shieldBridgeCorridor_subset_margin
#print axioms shieldBridgeWalk_lift

end KiwiLean.R404.Triangular
