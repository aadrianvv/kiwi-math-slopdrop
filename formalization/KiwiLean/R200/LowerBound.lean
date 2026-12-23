import KiwiLean.R200.Ending
import KiwiLean.R200.OrderMean
import Mathlib.Tactic.Tauto

namespace KiwiLean.R200

open KiwiLean.R209

noncomputable def endingTriple {p : ℕ} (o1 o2 o3 : Order p) (a : Fin p) : ℕ × ℕ × ℕ :=
  (endingLength o1 o2 a, endingLength o1 o3 a, endingLength o2 o3 a)

theorem exists_same_orientation {p : ℕ} (o1 o2 o3 : Order p) {a b : Fin p} (hab : a ≠ b) :
    ((o1 a < o1 b ∧ o2 a < o2 b) ∨ (o1 b < o1 a ∧ o2 b < o2 a)) ∨
    ((o1 a < o1 b ∧ o3 a < o3 b) ∨ (o1 b < o1 a ∧ o3 b < o3 a)) ∨
    ((o2 a < o2 b ∧ o3 a < o3 b) ∨ (o2 b < o2 a ∧ o3 b < o3 a)) := by
  have h1 : o1 a < o1 b ∨ o1 b < o1 a := lt_or_gt_of_ne (o1.injective.ne hab)
  have h2 : o2 a < o2 b ∨ o2 b < o2 a := lt_or_gt_of_ne (o2.injective.ne hab)
  have h3 : o3 a < o3 b ∨ o3 b < o3 a := lt_or_gt_of_ne (o3.injective.ne hab)
  tauto

theorem endingTriple_injective {p : ℕ} (o1 o2 o3 : Order p) :
    Function.Injective (endingTriple o1 o2 o3) := by
  intro a b hab
  by_contra hne
  rcases exists_same_orientation o1 o2 o3 hne with h12 | h13 | h23
  · rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs := endingLength_strictMono h1 h2
      have heq := congrArg Prod.fst hab
      change endingLength o1 o2 a = endingLength o1 o2 b at heq
      omega
    · have hs := endingLength_strictMono h1 h2
      have heq := congrArg Prod.fst hab
      change endingLength o1 o2 a = endingLength o1 o2 b at heq
      omega
  · rcases h13 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have hs := endingLength_strictMono h1 h3
      have heq := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) hab
      change endingLength o1 o3 a = endingLength o1 o3 b at heq
      omega
    · have hs := endingLength_strictMono h1 h3
      have heq := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) hab
      change endingLength o1 o3 a = endingLength o1 o3 b at heq
      omega
  · rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have hs := endingLength_strictMono h2 h3
      have heq := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) hab
      change endingLength o2 o3 a = endingLength o2 o3 b at heq
      omega
    · have hs := endingLength_strictMono h2 h3
      have heq := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) hab
      change endingLength o2 o3 a = endingLength o2 o3 b at heq
      omega

theorem card_le_commonOrderLength_product {p : ℕ} (o1 o2 o3 : Order p) :
    p ≤ commonOrderLength o1 o2 * commonOrderLength o1 o3 * commonOrderLength o2 o3 := by
  let L12 := commonOrderLength o1 o2
  let L13 := commonOrderLength o1 o3
  let L23 := commonOrderLength o2 o3
  let f : Fin p → Fin L12 × Fin L13 × Fin L23 := fun a =>
    (⟨endingLength o1 o2 a - 1, by
      have hlo := one_le_endingLength o1 o2 a
      have hhi := endingLength_le o1 o2 a
      dsimp only [L12]
      omega⟩,
     ⟨endingLength o1 o3 a - 1, by
      have hlo := one_le_endingLength o1 o3 a
      have hhi := endingLength_le o1 o3 a
      dsimp only [L13]
      omega⟩,
     ⟨endingLength o2 o3 a - 1, by
      have hlo := one_le_endingLength o2 o3 a
      have hhi := endingLength_le o2 o3 a
      dsimp only [L23]
      omega⟩)
  have hf : Function.Injective f := by
    intro a b hab
    apply endingTriple_injective o1 o2 o3
    have h1 := congrArg (fun t : Fin L12 × Fin L13 × Fin L23 => t.1.val) hab
    have h2 := congrArg (fun t : Fin L12 × Fin L13 × Fin L23 => t.2.1.val) hab
    have h3 := congrArg (fun t : Fin L12 × Fin L13 × Fin L23 => t.2.2.val) hab
    simp only [f] at h1 h2 h3
    have ha12 := one_le_endingLength o1 o2 a
    have hb12 := one_le_endingLength o1 o2 b
    have ha13 := one_le_endingLength o1 o3 a
    have hb13 := one_le_endingLength o1 o3 b
    have ha23 := one_le_endingLength o2 o3 a
    have hb23 := one_le_endingLength o2 o3 b
    apply Prod.ext
    · change endingLength o1 o2 a = endingLength o1 o2 b
      omega
    · apply Prod.ext
      · change endingLength o1 o3 a = endingLength o1 o3 b
        omega
      · change endingLength o2 o3 a = endingLength o2 o3 b
        omega
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, Fintype.card_prod, L12, L13, L23, Nat.mul_assoc] using hc

end KiwiLean.R200
