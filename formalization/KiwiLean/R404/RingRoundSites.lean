import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Exact digitization of a round chart core in an axial lattice window -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set

theorem round_sites {ι : Type*} (x : ι → ℂ) (i : ι → ℕ) (U : Set ℂ)
    (f g : ℂ → ℂ) {R N s : ℝ} (sp : 0 < s) (np : 0 < N)
    (lo : N ≤ R) (hi : R ≤ 2*N)
    (left : LeftInvOn g f U)
    (lattice : ∀ z, ‖x z‖ ≤ 3*(i z:ℝ) ∧ (i z:ℝ) ≤ 2*‖x z‖)
    (forward : ∀ z : ℂ, ‖z‖ ≤ 3*s*R → z ∈ U ∧ ‖f z‖ ≤ 10*s)
    (back : ∀ w : ℂ, ‖w‖ ≤ 10*s → ‖g w‖ < 20*s*R) :
    {z | i z ≤ ⌊s*N⌋₊} ⊆ {z | x z ∈ U ∧ ‖f (x z)‖ ≤ 10*s} ∧
    {z | x z ∈ U ∧ ‖f (x z)‖ ≤ 10*s} ⊆ {z | i z ≤ ⌊80*s*N⌋₊} := by
  constructor
  · intro z hz
    have d : (i z:ℝ) ≤ s*N := (Nat.cast_le.mpr (show i z ≤ ⌊s*N⌋₊ from hz)).trans
      (Nat.floor_le (mul_nonneg sp.le np.le))
    apply forward
    linarith only [(lattice z).1,d,mul_le_mul_of_nonneg_left lo sp.le]
  rintro z ⟨inside,paint⟩
  have bound := back (f (x z)) paint
  rw [left inside] at bound
  apply Nat.le_floor
  linarith only [(lattice z).2,bound,mul_le_mul_of_nonneg_left hi sp.le]

#print axioms round_sites
end KiwiLean.R404.RingTransfer
