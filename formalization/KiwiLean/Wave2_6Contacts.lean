module
public import KiwiLean.Wave2_6Parity
public import KiwiLean.Wave2_6Split
public import KiwiLean.Wave2_6Tighten
import Mathlib.Tactic.Linarith

/-! Midpoints of contact points for a finite separating family. -/
public section
namespace KiwiLean.Wave2_6
open Finset

private theorem score_midpoint {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) {a b : LatticePoint d}
    (h : paritySignature a = paritySignature b) :
    L (standardLattice (latticeMidpoint a b)) + L (standardLattice (latticeMidpoint a b)) =
    L (standardLattice a) + L (standardLattice b) := by
  rw [← map_add, ← map_add]
  congr 1
  funext i
  have hi := congrFun (twice_latticeMidpoint h) i
  change latticeMidpoint a b i + latticeMidpoint a b i = a i + b i at hi
  change ((latticeMidpoint a b i : ℤ) : ℝ) + ((latticeMidpoint a b i : ℤ) : ℝ) = (a i : ℝ) + (b i : ℝ)
  exact_mod_cast hi

/-- The contact coordinates are distinct: every row strictly exposes its own contact. -/
theorem contact_card {I Z : Type*} [DecidableEq Z] (W : Finset (I × Z)) (f : I → Z → ℝ)
    (hs : ∀ p ∈ W, ∀ q ∈ W, p ≠ q → f p.1 q.2 < f p.1 p.2) :
    (W.image Prod.snd).card = W.card := by
  apply card_image_of_injOn
  intro a ha b hb h
  by_contra hn
  have hh := hs a ha b hb hn
  exact (ne_of_lt hh) (congrArg (f a.1) h.symm)

/-- Every excluded lattice point meets at least one tightened cut.
Two distinct contacts or original common points have their midpoint strictly
inside every cut, so an integral such midpoint lies among the common points. -/
theorem contact_midpointClosed {d : ℕ} {I : Type*} (B X : Finset (LatticePoint d))
    (L : I → (Fin d → ℝ) →ₗ[ℝ] ℝ) (W : Finset (I × LatticePoint d))
    (hB : ∀ a ∈ B, ∀ b ∈ B, paritySignature a = paritySignature b → latticeMidpoint a b ∈ B)
    (hx : X ⊆ B) (hw : ∀ p ∈ W, p.2 ∈ B)
    (hs : ∀ p ∈ W, ∀ q ∈ W, p ≠ q →
      L p.1 (standardLattice q.2) < L p.1 (standardLattice p.2))
    (hX : ∀ p ∈ W, ∀ x ∈ X, L p.1 (standardLattice x) < L p.1 (standardLattice p.2))
    (hc : ∀ z ∈ B, z ∉ X → ∃ p ∈ W,
      L p.1 (standardLattice p.2) ≤ L p.1 (standardLattice z)) :
    MidpointClosed (W.image Prod.snd) X := by
  classical
  have hin {z} (h : z ∈ W.image Prod.snd ∨ z ∈ X) : z ∈ B := by
    rcases h with h | h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact hw _ hp
    · exact hx h
  intro a b ha hb hne he
  by_contra hm
  obtain ⟨p,hp,hcut⟩ := hc _ (hB _ (hin ha) _ (hin hb) he) hm
  have hlt {z} (hz : z ∈ W.image Prod.snd ∨ z ∈ X) (hne : z ≠ p.2) :
      L p.1 (standardLattice z) < L p.1 (standardLattice p.2) := by
    rcases hz with hz | hz
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      exact hs _ hp _ hq (fun h => hne (congrArg Prod.snd h.symm))
    · exact hX _ hp _ hz
  have hle {z} (hz : z ∈ W.image Prod.snd ∨ z ∈ X) :
      L p.1 (standardLattice z) ≤ L p.1 (standardLattice p.2) := by
    by_cases heq : z = p.2
    · exact heq ▸ le_rfl
    · exact (hlt hz heq).le
  have hmid := score_midpoint (L p.1) he
  by_cases heq : a = p.2
  · have hh := hlt hb (fun h => hne (heq.trans h.symm))
    linarith only [hmid,hcut,hh,hle ha]
  · linarith only [hmid,hcut,hlt ha heq,hle hb]

#print axioms contact_midpointClosed
end KiwiLean.Wave2_6
