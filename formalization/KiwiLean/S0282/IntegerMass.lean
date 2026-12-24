module

public import KiwiLean.S0282.Cardinality
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators Pointwise

noncomputable section

lemma inBox_of_mem_shellSums {m d R w : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : ∀ a ∈ A, ∀ j, |a j| ≤ (m : ℤ)) {u : Fin d → ℤ}
    (hu : u ∈ shellSums A R w) : InBox m u := by
  intro j
  have h := sumBox_of_mem_shellSums hA hu j
  change |u j| ≤ 4 * (m : ℤ)
  have hm : (0 : ℤ) ≤ m := by positivity
  linarith

lemma embedded_sum_mem_embeddedShellSums_iff {m d R w : ℕ} {A : Finset (Fin d → ℤ)}
    (hm : 0 < m) (hA : A ⊆ sphere m d R) {p : (Fin d → ℤ) × (Fin d → ℤ)}
    (hp : p ∈ A ×ˢ A) :
    embed m p.1 + embed m p.2 ∈ embeddedShellSums m A R w ↔ ¬badPair w p := by
  classical
  have hp' := Finset.mem_product.mp hp
  have hbox : ∀ a ∈ A, ∀ j, |a j| ≤ (m : ℤ) := by
    intro a ha j
    exact abs_le_of_mem_box (Finset.mem_filter.mp (hA ha)).1 j
  rw [← embed_add]
  constructor
  · intro h
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp h
    have huBox : InBox m u := inBox_of_mem_shellSums hbox hu
    have hsumBox : InBox m (p.1 + p.2) :=
      inBox_add_of_mem_sphere (hA hp'.1) (hA hp'.2)
    have hvector : p.1 + p.2 = u :=
      (embed_injective hm huBox hsumBox hEq).symm
    apply (mem_shellSums_sum_iff hA hp).mp
    rwa [hvector]
  · intro h
    apply Finset.mem_image.mpr
    exact ⟨p.1 + p.2, (mem_shellSums_sum_iff hA hp).mpr h, rfl⟩

lemma integerWeightedMass_embeddedShellSums_eq {m d R w : ℕ} {A : Finset (Fin d → ℤ)}
    (hm : 0 < m) (hA : A ⊆ sphere m d R) :
    integerWeightedMass (embeddedCell m A) (embeddedShellSums m A R w) =
      weightedGoodMass A R w := by
  classical
  rw [integerWeightedMass_eq_card_filter, weightedGoodMass_eq_goodPairs hA]
  symm
  apply Finset.card_bij (fun p _ ↦ (embed m p.1, embed m p.2))
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpA := Finset.mem_product.mp hp'.1
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_image.mpr ⟨p.1, hpA.1, rfl⟩,
        Finset.mem_image.mpr ⟨p.2, hpA.2, rfl⟩⟩
    · exact (embedded_sum_mem_embeddedShellSums_iff hm hA hp'.1).mpr hp'.2
  · intro p hp q hq hEq
    have hpA := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hqA := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    have hp1 : p.1 = q.1 := embed_injective hm
      (inBox_of_mem_sphere (hA hpA.1)) (inBox_of_mem_sphere (hA hqA.1)) h1
    have hp2 : p.2 = q.2 := embed_injective hm
      (inBox_of_mem_sphere (hA hpA.2)) (inBox_of_mem_sphere (hA hqA.2)) h2
    exact Prod.ext hp1 hp2
  · intro b hb
    rcases b with ⟨b1, b2⟩
    have hb' := Finset.mem_filter.mp hb
    have hbA := Finset.mem_product.mp hb'.1
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbA.1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hbA.2
    refine ⟨(x, y), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr ⟨hx, hy⟩
    · exact (embedded_sum_mem_embeddedShellSums_iff hm hA
        (Finset.mem_product.mpr ⟨hx, hy⟩)).mp hb'.2

lemma integerWeightedMass_le_card_sq (A S : Finset ℤ) :
    integerWeightedMass A S ≤ A.card * A.card := by
  classical
  rw [integerWeightedMass_eq_card_filter]
  calc
    ((A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ S).card ≤ (A ×ˢ A).card :=
      Finset.card_filter_le _ _
    _ = A.card * A.card := Finset.card_product A A

lemma integerWeightedMass_div_card_sq_le_one (A S : Finset ℤ) (hn : 0 < A.card) :
    (integerWeightedMass A S : ℝ) / (A.card : ℝ) ^ 2 ≤ 1 := by
  have hnR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hn
  have h := integerWeightedMass_le_card_sq A S
  have hreal : (integerWeightedMass A S : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    exact_mod_cast (show integerWeightedMass A S ≤ A.card ^ 2 by simpa [pow_two] using h)
  apply (div_le_iff₀ (pow_pos hnR 2)).2
  simpa using hreal

lemma integerWeightedMass_finiteShellConstruction {m d R q ℓ t w : ℕ}
    (C : FiniteShellConstruction m d R q ℓ t w) (hm : 0 < m) :
    integerWeightedMass
      (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s))
      (embeddedShellSums m (cell (sphere m d R) (syndromeInt C.H) C.s) R w) =
      weightedGoodMass (cell (sphere m d R) (syndromeInt C.H) C.s) R w := by
  apply integerWeightedMass_embeddedShellSums_eq hm
  intro a ha
  exact (Finset.mem_filter.mp ha).1

lemma finiteShellConstruction_mass_bounds {m d R q ℓ t w : ℕ}
    (C : FiniteShellConstruction m d R q ℓ t w) (hm : 0 < m)
    (hn : 0 < (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s)).card) :
    1 - 8 * (4 * (d : ℝ) * (m : ℝ) ^ 4 / (w : ℝ) ^ 2 +
        (q : ℝ) ^ ℓ / (sphere m d R).card) ≤
      (integerWeightedMass
        (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s))
        (embeddedShellSums m (cell (sphere m d R) (syndromeInt C.H) C.s) R w) : ℝ) /
        (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s)).card ^ 2 ∧
      (integerWeightedMass
        (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s))
        (embeddedShellSums m (cell (sphere m d R) (syndromeInt C.H) C.s) R w) : ℝ) /
        (embeddedCell m (cell (sphere m d R) (syndromeInt C.H) C.s)).card ^ 2 ≤ 1 := by
  constructor
  · rw [embeddedCell_card_sphere hm C.H C.s] at hn ⊢
    rw [integerWeightedMass_finiteShellConstruction C hm]
    have hnR : (0 : ℝ) < (cell (sphere m d R) (syndromeInt C.H) C.s).card := by
      exact_mod_cast hn
    exact (le_div_iff₀ (pow_pos hnR 2)).2 C.mass_lower
  · exact integerWeightedMass_div_card_sq_le_one _ _ hn

end

end KiwiLean.S0282
