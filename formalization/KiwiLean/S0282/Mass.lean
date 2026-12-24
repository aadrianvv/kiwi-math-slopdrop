module

public import KiwiLean.S0282.Sums
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

def cellBadPairs {d : ℕ} (A : Finset (Fin d → ℤ)) (w : ℕ) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ)) := by
  classical
  exact (A ×ˢ A).filter (badPair w)

def goodPairs {d : ℕ} (A : Finset (Fin d → ℤ)) (w : ℕ) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ)) := by
  classical
  exact (A ×ˢ A).filter fun p ↦ ¬badPair w p

def pairReps {d : ℕ} (A : Finset (Fin d → ℤ)) (u : Fin d → ℤ) :
    Finset ((Fin d → ℤ) × (Fin d → ℤ)) := by
  classical
  exact (A ×ˢ A).filter fun p ↦ p.1 + p.2 = u

def weightedGoodMass {d : ℕ} (A : Finset (Fin d → ℤ)) (R w : ℕ) : ℕ := by
  classical
  exact ∑ u ∈ shellSums A R w, (pairReps A u).card

lemma card_cellBadPairs_add_goodPairs {d : ℕ} (A : Finset (Fin d → ℤ)) (w : ℕ) :
    (cellBadPairs A w).card + (goodPairs A w).card = A.card * A.card := by
  classical
  simpa [cellBadPairs, goodPairs, Finset.card_product] using
    (Finset.card_filter_add_card_filter_not (s := A ×ˢ A) (badPair w))

lemma mem_shellSums_sum_iff {m d R w : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : A ⊆ sphere m d R) {p : (Fin d → ℤ) × (Fin d → ℤ)}
    (hp : p ∈ A ×ˢ A) : p.1 + p.2 ∈ shellSums A R w ↔ ¬badPair w p := by
  classical
  have hpSphere : p ∈ sphere m d R ×ˢ sphere m d R :=
    Finset.mem_product.mpr ⟨hA (Finset.mem_product.mp hp).1, hA (Finset.mem_product.mp hp).2⟩
  have himage : p.1 + p.2 ∈ sumSet A := by
    apply Finset.mem_image.mpr
    exact ⟨p, hp, rfl⟩
  simp only [shellSums, Finset.mem_filter, himage, true_and]
  exact (not_congr (badPair_iff_shellBadValue hpSphere)).symm

lemma weightedGoodMass_eq_goodPairs {m d R w : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : A ⊆ sphere m d R) : weightedGoodMass A R w = (goodPairs A w).card := by
  classical
  calc
    weightedGoodMass A R w =
        ((A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ shellSums A R w).card := by
      simpa [weightedGoodMass, pairReps] using
        (Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) (shellSums A R w)
          (fun p ↦ p.1 + p.2))
    _ = (goodPairs A w).card := by
      apply congrArg Finset.card
      ext p
      by_cases hp : p ∈ A ×ˢ A
      · simp only [goodPairs, Finset.mem_filter, hp, true_and]
        exact mem_shellSums_sum_iff (w := w) hA hp
      · simp [goodPairs, hp]

lemma sameCellBad_shellBadPairs {m d R q ℓ w : ℕ}
    (H : Fin ℓ → Fin d → ZMod q) (s : Fin ℓ → ZMod q) :
    sameCellBad (syndromeInt H) (shellBadPairs m d R w) s =
      cellBadPairs (cell (sphere m d R) (syndromeInt H) s) w := by
  classical
  ext p
  constructor
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hpB := Finset.mem_filter.mp hp'.1
    have hpE := hpB.1
    have hpA : p ∈ cell (sphere m d R) (syndromeInt H) s ×ˢ
        cell (sphere m d R) (syndromeInt H) s := by
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpE).1, hp'.2.1⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpE).2, hp'.2.2⟩⟩
    have hb : badPair w p := by
      have hps : p ∈ sphereBad (sphere m d R) w := by
        rw [← shellBadPairs_eq_sphereBad]
        exact hp'.1
      exact (Finset.mem_filter.mp hps).2
    exact Finset.mem_filter.mpr ⟨hpA, hb⟩
  · intro hp
    have hp' := Finset.mem_filter.mp hp
    have hpA := Finset.mem_product.mp hp'.1
    have hpE : p ∈ sphere m d R ×ˢ sphere m d R := by
      apply Finset.mem_product.mpr
      exact ⟨(Finset.mem_filter.mp hpA.1).1, (Finset.mem_filter.mp hpA.2).1⟩
    have hpShell : p ∈ shellBadPairs m d R w := by
      rw [shellBadPairs_eq_sphereBad]
      exact Finset.mem_filter.mpr ⟨hpE, hp'.2⟩
    apply Finset.mem_filter.mpr
    exact ⟨hpShell, (Finset.mem_filter.mp hpA.1).2, (Finset.mem_filter.mp hpA.2).2⟩

lemma weightedGoodMass_lower_of_bad_le {m d R q ℓ w : ℕ}
    (H : Fin ℓ → Fin d → ZMod q) (s : Fin ℓ → ZMod q) {c : ℝ}
    (hbad : (sameCellBad (syndromeInt H) (shellBadPairs m d R w) s).card ≤
      c * ((cell (sphere m d R) (syndromeInt H) s).card : ℝ) ^ 2) :
    (1 - c) * ((cell (sphere m d R) (syndromeInt H) s).card : ℝ) ^ 2 ≤
      (weightedGoodMass (cell (sphere m d R) (syndromeInt H) s) R w : ℝ) := by
  classical
  let A := cell (sphere m d R) (syndromeInt H) s
  have hsame := sameCellBad_shellBadPairs (m := m) (d := d) (R := R) (w := w) H s
  rw [hsame] at hbad
  have hmass : weightedGoodMass A R w = (goodPairs A w).card := by
    apply weightedGoodMass_eq_goodPairs
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  rw [hmass]
  have hpart := card_cellBadPairs_add_goodPairs A w
  have hpartReal : ((cellBadPairs A w).card : ℝ) + ((goodPairs A w).card : ℝ) =
      (A.card : ℝ) * (A.card : ℝ) := by exact_mod_cast hpart
  have hsq : (A.card : ℝ) * (A.card : ℝ) = (A.card : ℝ) ^ 2 := by ring
  rw [hsq] at hpartReal
  dsimp [A] at hbad hpartReal ⊢
  nlinarith

end

end KiwiLean.S0282
