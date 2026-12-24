module

public import KiwiLean.S0282.Mass
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

def embeddedCell {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℤ)) : Finset ℤ := by
  classical
  exact A.image (embed m)

lemma inBox_of_mem_sphere {m d R : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ sphere m d R) : InBox m x := by
  intro j
  have h := abs_le_of_mem_box (Finset.mem_filter.mp hx).1 j
  have hm : (0 : ℤ) ≤ m := by positivity
  change |x j| ≤ 4 * (m : ℤ)
  linarith

lemma inBox_add_of_mem_sphere {m d R : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ sphere m d R) (hy : y ∈ sphere m d R) : InBox m (x + y) := by
  intro j
  have h1 := abs_le_of_mem_box (Finset.mem_filter.mp hx).1 j
  have h2 := abs_le_of_mem_box (Finset.mem_filter.mp hy).1 j
  have h := abs_add_le (x j) (y j)
  have hm : (0 : ℤ) ≤ m := by positivity
  change |x j + y j| ≤ 4 * (m : ℤ)
  linarith

lemma inBox_two_smul_of_mem_sphere {m d R : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ sphere m d R) : InBox m ((2 : ℤ) • x) := by
  intro j
  have h := abs_le_of_mem_box (Finset.mem_filter.mp hx).1 j
  have hm : (0 : ℤ) ≤ m := by positivity
  change |((2 : ℤ) • x) j| ≤ 4 * (m : ℤ)
  calc
    |((2 : ℤ) • x) j| = 2 * |x j| := by simp [abs_mul]
    _ ≤ 2 * (m : ℤ) := by linarith
    _ ≤ 4 * (m : ℤ) := by linarith

lemma constant_of_embeddedCell_threeAP {m d R q ℓ : ℕ} (hm : 0 < m)
    (H : Fin ℓ → Fin d → ZMod q) (s : Fin ℓ → ZMod q) {x z u : ℤ}
    (hx : x ∈ embeddedCell m (cell (sphere m d R) (syndromeInt H) s))
    (hz : z ∈ embeddedCell m (cell (sphere m d R) (syndromeInt H) s))
    (hu : u ∈ embeddedCell m (cell (sphere m d R) (syndromeInt H) s))
    (he : x + z = 2 * u) : x = u ∧ u = z := by
  classical
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
  have hxS : x' ∈ sphere m d R := (Finset.mem_filter.mp hx').1
  have hzS : z' ∈ sphere m d R := (Finset.mem_filter.mp hz').1
  have huS : u' ∈ sphere m d R := (Finset.mem_filter.mp hu').1
  have hvector : x' + z' = (2 : ℤ) • u' :=
    threeAP_of_embed_eq hm (inBox_add_of_mem_sphere hxS hzS)
      (inBox_two_smul_of_mem_sphere huS) he
  obtain ⟨hxu, huz⟩ := constant_of_integer_sphere_threeAP hxS hzS huS hvector
  exact ⟨congrArg (embed m) hxu, congrArg (embed m) huz⟩

structure FiniteShellConstruction (m d R q ℓ t w : ℕ) where
  H : Fin ℓ → Fin d → ZMod q
  s : Fin ℓ → ZMod q
  kernel : NoShortKernel H t
  card_lower : ((sphere m d R).card : ℝ) / (2 * (q : ℝ) ^ ℓ) ≤
    (cell (sphere m d R) (syndromeInt H) s).card
  bad_upper : (sameCellBad (syndromeInt H) (shellBadPairs m d R w) s).card ≤
    8 * (4 * (d : ℝ) * (m : ℝ) ^ 4 / (w : ℝ) ^ 2 +
      (q : ℝ) ^ ℓ / (sphere m d R).card) *
      ((cell (sphere m d R) (syndromeInt H) s).card : ℝ) ^ 2
  mass_lower : (1 - 8 * (4 * (d : ℝ) * (m : ℝ) ^ 4 / (w : ℝ) ^ 2 +
      (q : ℝ) ^ ℓ / (sphere m d R).card)) *
      ((cell (sphere m d R) (syndromeInt H) s).card : ℝ) ^ 2 ≤
    (weightedGoodMass (cell (sphere m d R) (syndromeInt H) s) R w : ℝ)
  ap_sums : ∀ x z u : Fin d → ℤ,
    x ∈ shellSums (cell (sphere m d R) (syndromeInt H) s) R w →
    z ∈ shellSums (cell (sphere m d R) (syndromeInt H) s) R w →
    u ∈ shellSums (cell (sphere m d R) (syndromeInt H) s) R w →
    x + z = (2 : ℤ) • u → x = u ∧ u = z
  ap_embeddedSums : ∀ x z u : ℤ,
    x ∈ embeddedShellSums m (cell (sphere m d R) (syndromeInt H) s) R w →
    z ∈ embeddedShellSums m (cell (sphere m d R) (syndromeInt H) s) R w →
    u ∈ embeddedShellSums m (cell (sphere m d R) (syndromeInt H) s) R w →
    x + z = 2 * u → x = u ∧ u = z
  ap_cell : ∀ x z u : Fin d → ℤ,
    x ∈ cell (sphere m d R) (syndromeInt H) s →
    z ∈ cell (sphere m d R) (syndromeInt H) s →
    u ∈ cell (sphere m d R) (syndromeInt H) s →
    x + z = (2 : ℤ) • u → x = u ∧ u = z
  ap_embeddedCell : ∀ x z u : ℤ,
    x ∈ embeddedCell m (cell (sphere m d R) (syndromeInt H) s) →
    z ∈ embeddedCell m (cell (sphere m d R) (syndromeInt H) s) →
    u ∈ embeddedCell m (cell (sphere m d R) (syndromeInt H) s) →
    x + z = 2 * u → x = u ∧ u = z

lemma exists_finiteShellConstruction {m d R q ℓ t w : ℕ} [Fact (Nat.Prime q)]
    (hm : 0 < m) (hE : 0 < (sphere m d R).card) (hd : 0 < d) (hw : 0 < w)
    (hq : 4 * (m : ℤ) < (q : ℤ)) (ht : (t : ℝ) = 2 * (w : ℝ))
    (hkernel : 4 * (t + 1) * (d * q) ^ t < q ^ ℓ) :
    Nonempty (FiniteShellConstruction m d R q ℓ t w) := by
  classical
  have hq2 : 2 * (m : ℤ) < (q : ℤ) := by
    have hmZ : (0 : ℤ) ≤ m := by positivity
    linarith
  obtain ⟨H, s, hker, hs, hbs⟩ := exists_large_shell_cell_of_random hE hd hw hq2 hkernel
  let A := cell (sphere m d R) (syndromeInt H) s
  let c : ℝ := 8 * (4 * (d : ℝ) * (m : ℝ) ^ 4 / (w : ℝ) ^ 2 +
    (q : ℝ) ^ ℓ / (sphere m d R).card)
  have hmass : (1 - c) * (A.card : ℝ) ^ 2 ≤ (weightedGoodMass A R w : ℝ) := by
    exact weightedGoodMass_lower_of_bad_le H s hbs
  refine ⟨{ H := H, s := s, kernel := hker, card_lower := hs, bad_upper := hbs,
            mass_lower := hmass, ap_sums := ?_, ap_embeddedSums := ?_, ap_cell := ?_,
            ap_embeddedCell := ?_ }⟩
  · intro x z u hx hz hu he
    exact constant_of_shellSums_threeAP H hker ht hm hq s hx hz hu he
  · intro x z u hx hz hu he
    exact constant_of_embeddedShellSums_threeAP H hker ht hm hq s hx hz hu he
  · intro x z u hx hz hu he
    exact constant_of_integer_sphere_threeAP (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hu).1 he
  · intro x z u hx hz hu he
    exact constant_of_embeddedCell_threeAP hm H s hx hz hu he

end

end KiwiLean.S0282
