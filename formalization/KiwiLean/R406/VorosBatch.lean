import KiwiLean.R406.VorosFinite
import Mathlib.Algebra.BigOperators.Fin

/-! Normalize the finite roots by their first element and extend their reciprocals by zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


structure Batch (ψ : ℝ → ℝ) (δ : ℝ) (n : ℕ) where
  Y : ℕ → ℝ
  r : ℝ
  rp : 0 < r
  norm : Y 0 = 1
  pos : ∀ i, i < n → 0 < Y i
  tail : ∀ i, n ≤ i → Y i = 0
  mono : Antitone Y
  eqn : ∀ i, i < n → r / Y i + ∑ j ∈ Finset.range n, ψ (Y j / Y i) = target δ i

theorem Kernel.batch {ψ : ℝ → ℝ} (k : Kernel ψ) {δ : ℝ} (p : 0 ≤ δ) (n : ℕ) :
    Nonempty (Batch ψ δ (n+1)) := by
  obtain ⟨U,up,m,h⟩ := k.finite_system p (n+1)
  let Y := fun i : ℕ => if e : i < n+1 then U 0 / U ⟨i,e⟩ else 0
  have E (i : ℕ) (e : i < n+1) : Y i = U 0 / U ⟨i,e⟩ := dite_eq_left e
  have P (i : ℕ) (e : i < n+1) : 0 < Y i := (E i e).symm ▸ div_pos (up _) (up _)
  have Z (i : ℕ) (e : n+1 ≤ i) : Y i = 0 := dite_eq_right (not_lt.mpr e)
  refine ⟨⟨Y,U 0,up 0,?_,P,Z,?_,?_⟩⟩
  · rw [E 0 (Nat.succ_pos n)]
    exact div_self (up 0).ne'
  · intro i j ij
    by_cases J : j < n+1
    · rw [E j J,E i (ij.trans_lt J)]
      exact div_le_div_of_nonneg_left (up _).le (up _) (m.monotone ij)
    rw [Z j (not_lt.mp J)]
    by_cases I : i < n+1
    · exact (P i I).le
    rw [Z i (not_lt.mp I)]
  intro i hi
  apply Eq.trans _ (h ⟨i,hi⟩)
  rw [←Fin.sum_univ_eq_sum_range,row,E i hi]
  have z := (up 0).ne'
  have a := (up ⟨i,hi⟩).ne'
  congr 1
  · field_simp
  apply Finset.sum_congr rfl
  intro j _
  rw [E _ j.isLt,Fin.eta]
  congr 1
  have b := (up j).ne'
  field_simp

end Voros
end KiwiLean.R406
