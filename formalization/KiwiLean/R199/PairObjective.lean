import KiwiLean.R199.SmallPrimeGap

/-!
# A quadratic objective for primes above the cube-root scale

The pair functional keeps the product restriction and counts ordered
pairs, including the diagonal. Its exact first variation around the
Hall set is separated from a quadratic error term.
-/

namespace KiwiLean.R199.Upper

open Finset
noncomputable section

def row (N : ℕ) (Q : Finset ℕ) (p : ℕ) := Q.filter fun q => p*q ≤ N

def pair (N : ℕ) (P Q : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (p:ℝ)⁻¹ * mass (row N Q p)

def objective (N : ℕ) (P : Finset ℕ) := mass P - pair N P P

def low (N : ℕ) (P : Finset ℕ) := P.filter fun p => p*p ≤ N
def high (N : ℕ) (P : Finset ℕ) := P.filter fun p => N < p*p

theorem pair_left {P Q : Finset ℕ} (d : Disjoint P Q) (N : ℕ) (T : Finset ℕ) :
    pair N (P ∪ Q) T = pair N P T + pair N Q T :=
  sum_union d

theorem mass_union {P Q : Finset ℕ} (d : Disjoint P Q) :
    mass (P ∪ Q) = mass P + mass Q := sum_union d

theorem pair_comm (N : ℕ) (P Q : Finset ℕ) : pair N P Q = pair N Q P := by
  simp only [pair, row, mass, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  rw [Nat.mul_comm, mul_ite, mul_ite, mul_comm ((p:ℝ)⁻¹)]
  simp

theorem pair_right {P Q : Finset ℕ} (d : Disjoint P Q) (N : ℕ) (T : Finset ℕ) :
    pair N T (P ∪ Q) = pair N T P + pair N T Q := by
  rw [pair_comm, pair_left d, pair_comm N P, pair_comm N Q]

theorem pair_mono {P Q : Finset ℕ} (sub : P ⊆ Q) (N : ℕ) (T : Finset ℕ) :
    pair N P T ≤ pair N Q T :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
    mul_nonneg (by positivity) (mass_nonneg _)

theorem split (N : ℕ) (P : Finset ℕ) :
    low N P ∪ high N P = P ∧ Disjoint (low N P) (high N P) := by
  constructor
  · ext p
    simp only [low, high, mem_union, mem_filter, ← not_le]
    tauto
  · apply disjoint_left.mpr
    intro p hp hq
    exact (mem_filter.mp hq).2.not_ge (mem_filter.mp hp).2

theorem pair_exact {N : ℕ} {P Q : Finset ℕ}
    (a : ∀ p ∈ P, p*p ≤ N) (b : ∀ q ∈ Q, q*q ≤ N) :
    pair N P Q = mass P * mass Q := by
  rw [pair, mass, sum_mul]
  apply sum_congr rfl
  intro p hp
  have eq : row N Q p = Q := by
    apply filter_true_of_mem
    intro q hq
    rcases le_total p q with l|l
    · exact (Nat.mul_le_mul_right q l).trans (b q hq)
    · exact (Nat.mul_le_mul_left p l).trans (a p hp)
  rw [eq]

theorem pair_high {N : ℕ} {P : Finset ℕ} (a : ∀ p ∈ P, N < p*p)
    (Q : Finset ℕ) : pair N P Q ≤ mass P * mass (low N Q) := by
  rw [pair, mass, sum_mul]
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mass_mono
  intro q hq
  obtain ⟨mem, prod⟩ := mem_filter.mp hq
  have qp : q ≤ p :=
    le_of_not_gt fun l => (a p hp).not_ge ((Nat.mul_le_mul_left _ l.le).trans prod)
  exact mem_filter.mpr ⟨mem,(Nat.mul_le_mul_right _ qp).trans prod⟩

theorem variation (N : ℕ) (P T : Finset ℕ) :
    objective N P - objective N T =
      mass (P \ T) - 2*pair N (P \ T) T -
      (mass (T \ P) - 2*pair N (T \ P) T) -
      pair N (P \ T) (P \ T) - pair N (T \ P) (T \ P) +
      2*pair N (P \ T) (T \ P) := by
  let B := P \ T
  let D := T \ P
  have pe : P ∪ D = T ∪ B := by ext; simp [D,B]; tauto
  have pd : Disjoint P D := disjoint_left.mpr (fun _ hp hd => (mem_sdiff.mp hd).2 hp)
  have tb : Disjoint T B := disjoint_left.mpr (fun _ ht hb => (mem_sdiff.mp hb).2 ht)
  have size := congrArg mass pe
  rw [mass_union pd, mass_union tb] at size
  have scalar (Q : Finset ℕ) := congrArg (fun U => pair N U Q) pe
  have h₁ := scalar P
  have h₂ := scalar T
  have h₃ := scalar B
  have h₄ := scalar D
  simp only [pair_left pd, pair_left tb] at h₁ h₂ h₃ h₄
  rw [pair_comm N D P, pair_comm N T P, pair_comm N B P] at h₁
  rw [pair_comm N T B, pair_comm N D B] at h₃
  rw [pair_comm N T D] at h₄
  unfold objective
  linarith

end
end KiwiLean.R199.Upper
