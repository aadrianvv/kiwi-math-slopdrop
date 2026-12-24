module

public import KiwiLean.S0282.SignTransfer
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

lemma energy_add_cast {d : ℕ} (x y : Fin d → ℤ) :
    (energy (x + y) : ℤ) = (energy x : ℤ) + (energy y : ℤ) + 2 * inner x y := by
  classical
  simp only [energy, inner, Pi.add_apply, Nat.cast_sum, Nat.cast_pow,
    Int.natCast_natAbs, sq_abs]
  calc
    _ = ∑ j, ((x j) ^ 2 + 2 * x j * y j + (y j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [add_pow_two]
    _ = (∑ j, (x j) ^ 2) + (∑ j, 2 * x j * y j) + ∑ j, (y j) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := by
      have h : (∑ j, 2 * x j * y j) = 2 * ∑ j, x j * y j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h]
      ring

def shellBadPairs (m d R w : ℕ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) := by
  classical
  exact (sphere m d R ×ˢ sphere m d R).filter fun q ↦
    (w : ℝ) < |‖vec (q.1 + q.2)‖ ^ 2 - 2 * (R : ℝ)|

lemma shellBadPairs_eq_sphereBad (m d R w : ℕ) :
    shellBadPairs m d R w = sphereBad (sphere m d R) w := by
  classical
  ext q
  by_cases hq : q ∈ sphere m d R ×ˢ sphere m d R
  · have hx : q.1 ∈ sphere m d R := (Finset.mem_product.mp hq).1
    have hy : q.2 ∈ sphere m d R := (Finset.mem_product.mp hq).2
    have hxZ : (energy q.1 : ℤ) = (R : ℤ) := by
      exact_mod_cast (Finset.mem_filter.mp hx).2
    have hyZ : (energy q.2 : ℤ) = (R : ℤ) := by
      exact_mod_cast (Finset.mem_filter.mp hy).2
    have henergy : (energy (q.1 + q.2) : ℤ) =
        2 * (R : ℤ) + 2 * inner q.1 q.2 := by
      rw [energy_add_cast, hxZ, hyZ]
      ring
    have hnorm : ‖vec (q.1 + q.2)‖ ^ 2 - 2 * (R : ℝ) =
        2 * (inner q.1 q.2 : ℝ) := by
      rw [norm_sq_vec_eq_energy]
      have hreal : (energy (q.1 + q.2) : ℝ) =
          2 * (R : ℝ) + 2 * (inner q.1 q.2 : ℝ) := by exact_mod_cast henergy
      rw [hreal]
      ring
    simp only [shellBadPairs, sphereBad, Finset.mem_filter, hq, true_and, badPair]
    rw [hnorm]
    norm_cast
  · simp [shellBadPairs, sphereBad, hq]

lemma exists_large_shell_cell_of_random {m d R q ℓ t w : ℕ} [Fact (Nat.Prime q)]
    (hE : 0 < (sphere m d R).card) (hd : 0 < d) (hw : 0 < w)
    (hq : 2 * (m : ℤ) < (q : ℤ))
    (hkernel : 4 * (t + 1) * (d * q) ^ t < q ^ ℓ) :
    ∃ H : Fin ℓ → Fin d → ZMod q, ∃ s : Fin ℓ → ZMod q, NoShortKernel H t ∧
      ((sphere m d R).card : ℝ) / (2 * (q : ℝ) ^ ℓ) ≤
        (cell (sphere m d R) (syndromeInt H) s).card ∧
      (sameCellBad (syndromeInt H) (shellBadPairs m d R w) s).card ≤
        8 * (4 * (d : ℝ) * (m : ℝ) ^ 4 / (w : ℝ) ^ 2 +
          (q : ℝ) ^ ℓ / (sphere m d R).card) *
          ((cell (sphere m d R) (syndromeInt H) s).card : ℝ) ^ 2 := by
  classical
  let E := sphere m d R
  let B := shellBadPairs m d R w
  let η : ℝ := 4 * (d : ℝ) * (m : ℝ) ^ 4 / (w : ℝ) ^ 2
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hBsub : B ⊆ E ×ˢ E := by
    exact Finset.filter_subset _ _
  have hbox : ∀ x ∈ E, ∀ y ∈ E, ∀ j, |x j - y j| < (q : ℤ) := by
    intro x hx y hy j
    exact abs_sub_lt_of_mem_sphere hx hy hq j
  have hcard : (B.card : ℝ) ≤ η * (E.card : ℝ) ^ 2 := by
    dsimp [B, η, E]
    rw [shellBadPairs_eq_sphereBad]
    simpa [mul_comm] using (card_sphereBad_le (m := m) (d := d) (R := R) hw)
  obtain ⟨H, s, hker, hs, hbs⟩ := exists_large_syndrome_cell_of_random
    E B η hE hη hd hBsub hbox hcard hkernel
  exact ⟨H, s, hker, hs, hbs⟩

end

end KiwiLean.S0282
