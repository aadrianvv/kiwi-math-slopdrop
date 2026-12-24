module

public import KiwiLean.S0282.Construction
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators Pointwise

noncomputable section

lemma embeddedCell_card_of_inBox {d : ℕ} {m : ℕ} {A : Finset (Fin d → ℤ)}
    (hm : 0 < m) (hA : ∀ x ∈ A, InBox m x) :
    (embeddedCell m A).card = A.card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact embed_injective hm (hA x hx) (hA y hy) hxy

lemma embeddedCell_card_sphere {m d R q ℓ : ℕ} (hm : 0 < m)
    (H : Fin ℓ → Fin d → ZMod q) (s : Fin ℓ → ZMod q) :
    (embeddedCell m (cell (sphere m d R) (syndromeInt H) s)).card =
      (cell (sphere m d R) (syndromeInt H) s).card := by
  classical
  apply embeddedCell_card_of_inBox hm
  intro x hx
  exact inBox_of_mem_sphere (Finset.mem_filter.mp hx).1

lemma sumSet_subset_box {m d : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : ∀ a ∈ A, ∀ j, |a j| ≤ (m : ℤ)) :
    sumSet A ⊆ box (2 * m) d := by
  classical
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  have hp' := Finset.mem_product.mp hp
  apply mem_box_of_abs_le
  intro j
  have h1 := hA p.1 hp'.1 j
  have h2 := hA p.2 hp'.2 j
  have h := abs_add_le (p.1 j) (p.2 j)
  change |p.1 j + p.2 j| ≤ ((2 * m : ℕ) : ℤ)
  push_cast
  linarith

def embeddedSumSet {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℤ)) : Finset ℤ := by
  classical
  exact (sumSet A).image (embed m)

lemma embeddedCell_add_eq_embeddedSumSet {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℤ)) :
    embeddedCell m A + embeddedCell m A = embeddedSumSet m A := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_image.mpr
    refine ⟨x + y, ?_, embed_add m x y⟩
    apply Finset.mem_image.mpr
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  · intro hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have hp' := Finset.mem_product.mp hp
    rw [embed_add]
    exact Finset.add_mem_add
      (Finset.mem_image.mpr ⟨p.1, hp'.1, rfl⟩)
      (Finset.mem_image.mpr ⟨p.2, hp'.2, rfl⟩)

lemma card_embeddedCell_add_le {d : ℕ} {m : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : ∀ a ∈ A, ∀ j, |a j| ≤ (m : ℤ)) :
    (embeddedCell m A + embeddedCell m A).card ≤ (4 * m + 1) ^ d := by
  classical
  rw [embeddedCell_add_eq_embeddedSumSet]
  calc
    (embeddedSumSet m A).card ≤ (sumSet A).card := Finset.card_image_le
    _ ≤ (box (2 * m) d).card := Finset.card_le_card (sumSet_subset_box hA)
    _ = (4 * m + 1) ^ d := by rw [card_box]; congr 2; omega

lemma card_embeddedCell_add_sphere_le {m d R q ℓ : ℕ}
    (H : Fin ℓ → Fin d → ZMod q) (s : Fin ℓ → ZMod q) :
    (embeddedCell m (cell (sphere m d R) (syndromeInt H) s) +
      embeddedCell m (cell (sphere m d R) (syndromeInt H) s)).card ≤
        (4 * m + 1) ^ d := by
  classical
  refine card_embeddedCell_add_le
    (A := cell (sphere m d R) (syndromeInt H) s) ?_
  intro a ha j
  exact abs_le_of_mem_box (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 j

lemma embeddedShellSums_subset_embeddedCell_add {d : ℕ} (m : ℕ)
    (A : Finset (Fin d → ℤ)) (R w : ℕ) :
    embeddedShellSums m A R w ⊆ embeddedCell m A + embeddedCell m A := by
  classical
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
  have hp' := Finset.mem_product.mp hp
  rw [embed_add]
  exact Finset.add_mem_add
    (Finset.mem_image.mpr ⟨p.1, hp'.1, rfl⟩)
    (Finset.mem_image.mpr ⟨p.2, hp'.2, rfl⟩)

def integerPairReps (A : Finset ℤ) (s : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact (A ×ˢ A).filter fun p ↦ p.1 + p.2 = s

def integerWeightedMass (A S : Finset ℤ) : ℕ := by
  classical
  exact ∑ s ∈ S, (integerPairReps A s).card

lemma integerWeightedMass_eq_card_filter (A S : Finset ℤ) :
    integerWeightedMass A S =
      ((A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ S).card := by
  classical
  simpa [integerWeightedMass, integerPairReps] using
    (Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) S (fun p ↦ p.1 + p.2))

lemma embeddedCell_card_lower_bound {m d R q ℓ : ℕ} (hm : 0 < m)
    (H : Fin ℓ → Fin d → ZMod q) (s : Fin ℓ → ZMod q)
    (hsphere : ((box m d).card : ℝ) / (d * m ^ 2 + 1 : ℕ) ≤ (sphere m d R).card)
    (hcell : ((sphere m d R).card : ℝ) / (2 * (q : ℝ) ^ ℓ) ≤
      (cell (sphere m d R) (syndromeInt H) s).card) :
    (((2 * m + 1) ^ d : ℕ) : ℝ) /
      (2 * (q : ℝ) ^ ℓ * ((d * m ^ 2 + 1 : ℕ) : ℝ)) ≤
      (embeddedCell m (cell (sphere m d R) (syndromeInt H) s)).card := by
  rw [embeddedCell_card_sphere hm H s]
  rw [card_box] at hsphere
  calc
    (((2 * m + 1) ^ d : ℕ) : ℝ) /
        (2 * (q : ℝ) ^ ℓ * ((d * m ^ 2 + 1 : ℕ) : ℝ)) =
        ((((2 * m + 1) ^ d : ℕ) : ℝ) / ((d * m ^ 2 + 1 : ℕ) : ℝ)) /
          (2 * (q : ℝ) ^ ℓ) := by
      field_simp
    _ ≤ ((sphere m d R).card : ℝ) / (2 * (q : ℝ) ^ ℓ) :=
      div_le_div_of_nonneg_right hsphere (by positivity)
    _ ≤ (cell (sphere m d R) (syndromeInt H) s).card := hcell

lemma embeddedCell_pos_of_lower_bound {m d R q ℓ : ℕ} (hm : 0 < m)
    (H : Fin ℓ → Fin d → ZMod q) (s : Fin ℓ → ZMod q)
    (hsphere : ((box m d).card : ℝ) / (d * m ^ 2 + 1 : ℕ) ≤ (sphere m d R).card)
    (hcell : ((sphere m d R).card : ℝ) / (2 * (q : ℝ) ^ ℓ) ≤
      (cell (sphere m d R) (syndromeInt H) s).card)
    (hpos : 0 < (((2 * m + 1) ^ d : ℕ) : ℝ) /
      (2 * (q : ℝ) ^ ℓ * ((d * m ^ 2 + 1 : ℕ) : ℝ))) :
    0 < (embeddedCell m (cell (sphere m d R) (syndromeInt H) s)).card := by
  have h := embeddedCell_card_lower_bound hm H s hsphere hcell
  have hR : (0 : ℝ) < (embeddedCell m (cell (sphere m d R) (syndromeInt H) s)).card :=
    lt_of_lt_of_le hpos h
  exact_mod_cast hR

lemma finiteShellConstruction_cardinality {m d R q ℓ t w : ℕ}
    (C : FiniteShellConstruction m d R q ℓ t w) (hm : 0 < m)
    (hsphere : ((box m d).card : ℝ) / (d * m ^ 2 + 1 : ℕ) ≤ (sphere m d R).card) :
    (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s)).card =
        (cell (sphere m d R) (syndromeInt C.H) C.s).card ∧
      (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s) +
        embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s)).card ≤
          (4 * m + 1) ^ d ∧
      (((2 * m + 1) ^ d : ℕ) : ℝ) /
        (2 * (q : ℝ) ^ ℓ * ((d * m ^ 2 + 1 : ℕ) : ℝ)) ≤
        (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s)).card := by
  exact ⟨embeddedCell_card_sphere hm C.H C.s,
    card_embeddedCell_add_sphere_le C.H C.s,
    embeddedCell_card_lower_bound hm C.H C.s hsphere C.card_lower⟩

end

end KiwiLean.S0282
