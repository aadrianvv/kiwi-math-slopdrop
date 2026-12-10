
import KiwiLean.Wave50_8Support.Wave50_8CharacterRows
import KiwiLean.Wave50_8Lower


open scoped BigOperators Topology
open Filter Equiv Equiv.Perm Real
namespace KiwiLean.Wave50_8

noncomputable def descentSignature {k : ℕ} (p : Perm (Fin (k+2))) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i => p i.succ < p i.castSucc)

noncomputable def exactDescentCount (k : ℕ) (I : Finset (Fin (k+1))) : ℕ :=
  Nat.card {p : Perm (Fin (k+2)) // descentSignature p = I}

noncomputable def exactCycleDescentCount (k : ℕ) (I : Finset (Fin (k+1))) : ℕ :=
  Nat.card {p : Perm (Fin (k+2)) // descentSignature p = I ∧ p.cycleType = {k+2}}

noncomputable def relativeCycleError (k : ℕ) (I : Finset (Fin (k+1))) : ℝ :=
  ((k:ℝ)+2)*exactCycleDescentCount k I / exactDescentCount k I - 1

theorem descentSignature_first {k : ℕ} (p : Perm (Fin (k+2))) :
    descentSignature p = {0} ↔ KiwiLean.Wave50_8Lower.FirstOnly p := by
  rw [KiwiLean.Wave50_8Lower.first_only_iff_adjacent]
  constructor
  · intro Hp i
    have H := Finset.ext_iff.mp Hp i
    simpa [descentSignature] using H
  · intro Hp
    apply Finset.ext
    intro i
    simpa [descentSignature] using Hp i

theorem relativeCycleError_first (k : ℕ) : relativeCycleError k {0} = 1/((k:ℝ)+1) := by
  have H := Nat.card_congr (Equiv.subtypeEquivRight
    (fun p : Perm (Fin (k+2)) => descentSignature_first p))
  have J := Nat.card_congr (Equiv.subtypeEquivRight
    (fun p : Perm (Fin (k+2)) => and_congr (descentSignature_first p)
      (show (p.cycleType = {k+2}) ↔ (p.cycleType = {k+2}) from Iff.rfl)))
  rw [← exactDescentCount,KiwiLean.Wave50_8Lower.first_only_count] at H
  rw [← exactCycleDescentCount,KiwiLean.Wave50_8Lower.first_cycle_count] at J
  rw [relativeCycleError,H,J]
  push_cast
  field_simp
  ring

/-- Rational character-theoretic interface for a fixed exact descent set.
Rows exclude the trivial and sign characters, and the two identities are
the dimension and error parts of the positive ribbon decomposition. -/
structure RibbonInputs (k : ℕ) (I : Finset (Fin (k+1))) where
  rows : Finset ℕ
  mult : ℕ → ℝ
  dim : ℕ → ℝ
  char : ℕ → ℕ → ℝ
  transpose : ℕ → Bool
  multNonneg : ∀ i ∈ rows, 0 ≤ mult i
  dimPos : ∀ i ∈ rows, 0 < dim i
  pos : 0 < ∑ i ∈ rows, mult i*dim i
  classify : ∀ i ∈ rows, CharacterRow (k+2) (dim i) (char i)
  dimension : (exactDescentCount k I:ℝ) = ∑ i ∈ rows, mult i*dim i
  error : ((k:ℝ)+2)*exactCycleDescentCount k I - exactDescentCount k I =
    ∑ i ∈ rows, mult i*correction (k+2) (transpose i) (char i)

theorem ribbon_relative_error {k : ℕ} {I : Finset (Fin (k+1))}
    (R : RibbonInputs k I) :
    relativeCycleError k I =
      (∑ i ∈ R.rows, R.mult i*correction (k+2) (R.transpose i) (R.char i)) /
        (∑ i ∈ R.rows, R.mult i*R.dim i) := by
  have H : (exactDescentCount k I:ℝ) ≠ 0 := (R.dimension.symm ▸ R.pos).ne'
  rw [relativeCycleError, ← R.error, ← R.dimension]
  field_simp

/-- Wave 50.8 for genuine permutation counts, from the explicit
ribbon-character interface. The singleton at zero denotes cut {1}
in one-based notation, and realizes the exact odd-size maximum. -/
theorem actual_uniform_cycle_error
    (input : ∀ k (I : Finset (Fin (k+1))), I.Nonempty → I ≠ Finset.univ →
      15 ≤ k+2 → RibbonInputs k I) :
    ∀ᶠ k : ℕ in atTop,
      (∀ I : Finset (Fin (k+1)), I.Nonempty → I ≠ Finset.univ →
        |relativeCycleError k I| ≤ 1/((k:ℝ)+2)+10/((k:ℝ)+2)^2) ∧
      (¬ Even (k+2) → (∀ I : Finset (Fin (k+1)), I.Nonempty → I ≠ Finset.univ →
        |relativeCycleError k I| ≤ 1/((k:ℝ)+1)) ∧
        ({0} : Finset (Fin (k+1))).Nonempty ∧ ({0} : Finset (Fin (k+1))) ≠ Finset.univ ∧
        |relativeCycleError k {0}| = 1/((k:ℝ)+1)) := by
  have H := (eventually_uniform_ribbon_bounds (ι := ℕ) (exp 1) (exp_nonneg 1)).filter_mono
    (tendsto_add_atTop_nat 2)
  filter_upwards [H, eventually_ge_atTop (15:ℕ)] with k hR hk
  have hB (I : Finset (Fin (k+1))) (hI : I.Nonempty) (hU : I ≠ Finset.univ) :=
    hR (input k I hI hU (by omega)).rows (input k I hI hU (by omega)).mult
      (input k I hI hU (by omega)).dim
      (fun i => correction (k+2) ((input k I hI hU (by omega)).transpose i)
        ((input k I hI hU (by omega)).char i))
      (input k I hI hU (by omega)).multNonneg (input k I hI hU (by omega)).dimPos
      (input k I hI hU (by omega)).pos
      (fun i hi => characterRowEstimate (k+2) (by omega) _ _ _
        ((input k I hI hU (by omega)).classify i hi))
  constructor
  · intro I hI hU
    rw [ribbon_relative_error (input k I hI hU (by omega))]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (hB I hI hU).1
  · intro hOdd
    refine ⟨?_,Finset.singleton_nonempty _,?_,?_⟩
    · intro I hI hU
      rw [ribbon_relative_error (input k I hI hU (by omega))]
      have HC : (((k+2:ℕ):ℝ)-1) = (k:ℝ)+1 := by push_cast; ring
      rw [← HC]
      exact (hB I hI hU).2 hOdd
    · intro he
      have hh := Finset.ext_iff.mp he (Fin.last k)
      have Hz : Fin.last k ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [Hz] at hh
    · rw [relativeCycleError_first,abs_of_nonneg (by positivity)]

#print axioms actual_uniform_cycle_error
end KiwiLean.Wave50_8
