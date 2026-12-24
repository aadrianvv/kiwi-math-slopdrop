module

public import KiwiLean.S0282.Shell
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

def shellBadValue (R w : ℕ) {d : ℕ} (u : Fin d → ℤ) : Prop :=
  (w : ℝ) < |‖vec u‖ ^ 2 - 2 * (R : ℝ)|

def sumSet {d : ℕ} (A : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := by
  classical
  exact (A ×ˢ A).image fun p ↦ p.1 + p.2

def shellSums {d : ℕ} (A : Finset (Fin d → ℤ)) (R w : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact (sumSet A).filter fun u ↦ ¬shellBadValue R w u

def embeddedShellSums {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℤ)) (R w : ℕ) : Finset ℤ := by
  classical
  exact (shellSums A R w).image (embed m)

lemma badPair_iff_shellBadValue {m d R w : ℕ} {p : (Fin d → ℤ) × (Fin d → ℤ)}
    (hp : p ∈ sphere m d R ×ˢ sphere m d R) :
    badPair w p ↔ shellBadValue R w (p.1 + p.2) := by
  classical
  have h := congrArg (fun F : Finset ((Fin d → ℤ) × (Fin d → ℤ)) ↦ p ∈ F)
    (shellBadPairs_eq_sphereBad m d R w)
  simpa [shellBadPairs, sphereBad, shellBadValue, hp] using h.symm

lemma sumBox_of_mem_sumSet {m d : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : ∀ a ∈ A, ∀ j, |a j| ≤ (m : ℤ)) {x : Fin d → ℤ}
    (hx : x ∈ sumSet A) : SumBox m x := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  have hp' := Finset.mem_product.mp hp
  have h1 := hA p.1 hp'.1
  have h2 := hA p.2 hp'.2
  intro j
  have h := abs_add_le (p.1 j) (p.2 j)
  have h1j := h1 j
  have h2j := h2 j
  dsimp [SumBox]
  linarith

lemma shell_of_mem_shellSums {d : ℕ} {A : Finset (Fin d → ℤ)} {R w : ℕ}
    {x : Fin d → ℤ} (hx : x ∈ shellSums A R w) : Shell (2 * (R : ℝ)) (w : ℝ) x := by
  classical
  exact le_of_not_gt (Finset.mem_filter.mp hx).2

lemma sumBox_of_mem_shellSums {m d : ℕ} {A : Finset (Fin d → ℤ)} {R w : ℕ}
    (hA : ∀ a ∈ A, ∀ j, |a j| ≤ (m : ℤ)) {x : Fin d → ℤ}
    (hx : x ∈ shellSums A R w) : SumBox m x := by
  classical
  exact sumBox_of_mem_sumSet hA (Finset.mem_filter.mp hx).1

lemma syndrome_of_mem_shellSums {q ℓ d : ℕ} {E : Finset (Fin d → ℤ)}
    (H : Fin ℓ → Fin d → ZMod q) (s : Fin ℓ → ZMod q) {x : Fin d → ℤ}
    (hx : x ∈ shellSums (cell E (syndromeInt H) s) R w) :
    syndromeInt H x = s + s := by
  classical
  have hxSum : x ∈ sumSet (cell E (syndromeInt H) s) := (Finset.mem_filter.mp hx).1
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxSum
  have hp' := Finset.mem_product.mp hp
  have h1 := (Finset.mem_filter.mp hp'.1).2
  have h2 := (Finset.mem_filter.mp hp'.2).2
  rw [syndromeInt_add, h1, h2]

lemma constant_of_shellSums_threeAP {m d R q ℓ t w : ℕ}
    (H : Fin ℓ → Fin d → ZMod q) (hker : NoShortKernel H t)
    (ht : (t : ℝ) = 2 * (w : ℝ)) (hm : 0 < m) (hq : 4 * (m : ℤ) < (q : ℤ))
    (s : Fin ℓ → ZMod q) {x z u : Fin d → ℤ}
    (hx : x ∈ shellSums (cell (sphere m d R) (syndromeInt H) s) R w)
    (hz : z ∈ shellSums (cell (sphere m d R) (syndromeInt H) s) R w)
    (hu : u ∈ shellSums (cell (sphere m d R) (syndromeInt H) s) R w)
    (he : x + z = (2 : ℤ) • u) : x = u ∧ u = z := by
  classical
  apply constant_of_embedded_shell_threeAP (C := 2 * (R : ℝ)) (w := (w : ℝ))
    hm hq H hker ht (s + s)
  · apply sumBox_of_mem_shellSums (x := x) (by
      intro a ha j
      exact abs_le_of_mem_box (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 j) hx
  · apply sumBox_of_mem_shellSums (x := z) (by
      intro a ha j
      exact abs_le_of_mem_box (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 j) hz
  · apply sumBox_of_mem_shellSums (x := u) (by
      intro a ha j
      exact abs_le_of_mem_box (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 j) hu
  · exact shell_of_mem_shellSums hx
  · exact shell_of_mem_shellSums hz
  · exact shell_of_mem_shellSums hu
  · exact syndrome_of_mem_shellSums H s hx
  · exact syndrome_of_mem_shellSums H s hz
  · exact syndrome_of_mem_shellSums H s hu
  · exact embed_eq_of_threeAP he

lemma constant_of_embeddedShellSums_threeAP {m d R q ℓ t w : ℕ}
    (H : Fin ℓ → Fin d → ZMod q) (hker : NoShortKernel H t)
    (ht : (t : ℝ) = 2 * (w : ℝ)) (hm : 0 < m) (hq : 4 * (m : ℤ) < (q : ℤ))
    (s : Fin ℓ → ZMod q) {x z u : ℤ}
    (hx : x ∈ embeddedShellSums m (cell (sphere m d R) (syndromeInt H) s) R w)
    (hz : z ∈ embeddedShellSums m (cell (sphere m d R) (syndromeInt H) s) R w)
    (hu : u ∈ embeddedShellSums m (cell (sphere m d R) (syndromeInt H) s) R w)
    (he : x + z = 2 * u) : x = u ∧ u = z := by
  classical
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hxu, huz⟩ := constant_of_embedded_shell_threeAP (C := 2 * (R : ℝ)) (w := (w : ℝ))
    hm hq H hker ht (s + s)
    (sumBox_of_mem_shellSums (by
      intro a ha j
      exact abs_le_of_mem_box (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 j) hx')
    (sumBox_of_mem_shellSums (by
      intro a ha j
      exact abs_le_of_mem_box (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 j) hz')
    (sumBox_of_mem_shellSums (by
      intro a ha j
      exact abs_le_of_mem_box (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 j) hu')
    (shell_of_mem_shellSums hx') (shell_of_mem_shellSums hz') (shell_of_mem_shellSums hu')
    (syndrome_of_mem_shellSums H s hx') (syndrome_of_mem_shellSums H s hz')
    (syndrome_of_mem_shellSums H s hu') he
  exact ⟨congrArg (embed m) hxu, congrArg (embed m) huz⟩

end

end KiwiLean.S0282
