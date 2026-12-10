import KiwiLean.Wave50_8Support.Wave50_8Actual

open scoped BigOperators Topology
open Filter Real ArithmeticFunction
namespace KiwiLean.Wave50_8

def cutsAsNaturals {k : ℕ} (I : Finset (Fin (k+1))) : Finset ℕ :=
  I.image (fun i => i.val+1)

def dividedCuts {k : ℕ} (I : Finset (Fin (k+1))) (d : ℕ) : Finset ℕ :=
  ((cutsAsNaturals I).filter (fun j => d ∣ j)).image (fun j => j/d)

noncomputable def betaAtSize (n : ℕ) (I : Finset ℕ) : ℕ :=
  if n < 2 then if I = ∅ then 1 else 0
  else exactDescentCount (n-2) (Finset.univ.filter (fun i => i.val+1 ∈ I))

/-- The nonidentity ribbon character values in the Elizalde–Troyka
Möbius formula, expressed as actual scaled exact-descent counts. -/
noncomputable def signedDivisorCount (k : ℕ) (I : Finset (Fin (k+1))) (d : ℕ) : ℝ :=
  (-1:ℝ)^(I.card-(dividedCuts I d).card) *
    betaAtSize ((k+2)/d) (dividedCuts I d)

/-- Explicit external symmetric-group representation of a ribbon.
In particular the input gives a pointwise expansion per divisor,
not a bound on the final sum or an asymptotic conclusion. -/
structure PublishedCharacterInputs (k : ℕ) (I : Finset (Fin (k+1))) where
  rows : Finset ℕ
  mult : ℕ → ℝ
  dim : ℕ → ℝ
  char : ℕ → ℕ → ℝ
  transpose : ℕ → Bool
  multNonneg : ∀ i ∈ rows, 0 ≤ mult i
  dimPos : ∀ i ∈ rows, 0 < dim i
  betaPositive : 0 < exactDescentCount k I
  classify : ∀ i ∈ rows, CharacterRow (k+2) (dim i) (char i)
  dimension : (exactDescentCount k I:ℝ) = ∑ i ∈ rows, mult i*dim i
  cycleFormula : ((k:ℝ)+2)*exactCycleDescentCount k I - exactDescentCount k I =
    ∑ d ∈ correctionDivisors (k+2), (moebius d:ℝ)*signedDivisorCount k I d
  ribbonFixedPartitionValue : ∀ d ∈ correctionDivisors (k+2),
    signedDivisorCount k I d =
      ∑ i ∈ rows, mult i * (if transpose i then (cycleSign (k+2) d:ℝ) else 1) * char i d

noncomputable def PublishedCharacterInputs.toRibbonInputs {k : ℕ}
    {I : Finset (Fin (k+1))} (P : PublishedCharacterInputs k I) : RibbonInputs k I where
  rows := P.rows
  mult := P.mult
  dim := P.dim
  char := P.char
  transpose := P.transpose
  multNonneg := P.multNonneg
  dimPos := P.dimPos
  pos := P.dimension ▸ (by exact_mod_cast P.betaPositive)
  classify := P.classify
  dimension := P.dimension
  error := by
    rw [P.cycleFormula]
    calc
      _ = ∑ d ∈ correctionDivisors (k+2), ∑ i ∈ P.rows,
          P.mult i * (rowWeight (k+2) (P.transpose i) d * P.char i d) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [P.ribbonFixedPartitionValue d hd, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold rowWeight
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [correction,Finset.mul_sum]

/-- The final result follows from named character identities, with the
ordinary/signed Möbius arithmetic, estimates, and transfer to the true
permutation counts verified in Lean. -/
theorem actual_uniform_cycle_error_of_character_data
    (input : ∀ k (I : Finset (Fin (k+1))), I.Nonempty → I ≠ Finset.univ →
      15 ≤ k+2 → PublishedCharacterInputs k I) :
    ∀ᶠ k : ℕ in atTop,
      (∀ I : Finset (Fin (k+1)), I.Nonempty → I ≠ Finset.univ →
        |relativeCycleError k I| ≤ 1/((k:ℝ)+2)+10/((k:ℝ)+2)^2) ∧
      (¬ Even (k+2) → (∀ I : Finset (Fin (k+1)), I.Nonempty → I ≠ Finset.univ →
        |relativeCycleError k I| ≤ 1/((k:ℝ)+1)) ∧
        ({0} : Finset (Fin (k+1))).Nonempty ∧ ({0} : Finset (Fin (k+1))) ≠ Finset.univ ∧
        |relativeCycleError k {0}| = 1/((k:ℝ)+1)) :=
  actual_uniform_cycle_error (fun k I hI hU hn => (input k I hI hU hn).toRibbonInputs)

#print axioms actual_uniform_cycle_error_of_character_data
end KiwiLean.Wave50_8
