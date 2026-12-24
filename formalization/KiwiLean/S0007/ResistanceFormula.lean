import KiwiLean.S0007.Parameters
import KiwiLean.S0007.WeightedComparisons
import Mathlib.Algebra.BigOperators.Fin

/-!
Verification of the elementary finite sums in the exact barbell resistance
expression. Complete-clique and corridor resistance entries are modeled by
their explicit values (2/j and the series path distance).
-/
namespace KiwiLean.S0007
noncomputable section
open scoped BigOperators

/-- Clique of size m+1, with vertex 0 attached to the corridor. -/
def cliqueDegree (m : ℕ) (x : Fin (m+1)) : ℝ :=
  if x = 0 then (m:ℝ)+1 else m

def cliqueTerminalDist (m : ℕ) (x : Fin (m+1)) : ℝ :=
  if x = 0 then 0 else 2/((m:ℝ)+1)

def cliqueResistance (m : ℕ) (x y : Fin (m+1)) : ℝ :=
  if x = y then 0 else 2/((m:ℝ)+1)

theorem clique_mass (m : ℕ) :
    weightMass (cliqueDegree m) = mass ((m:ℝ)+1) := by
  unfold weightMass
  simp [cliqueDegree, Fin.sum_univ_succ, mass]
  ring

theorem clique_terminal_sum (m : ℕ) :
    (∑ i : Fin (m+1), cliqueDegree m i * cliqueTerminalDist m i) =
      fromTerminal ((m:ℝ)+1) := by
  simp [cliqueDegree, cliqueTerminalDist, Fin.sum_univ_succ, fromTerminal]
  ring

theorem clique_square_mass (m : ℕ) :
    (∑ i : Fin (m+1), cliqueDegree m i ^ 2) = ((m:ℝ)+1)^2+(m:ℝ)^3 := by
  simp [cliqueDegree, Fin.sum_univ_succ]
  ring

private theorem uniform_offdiag_numerator {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (c : ℝ) :
    weightedNumerator d (fun i j ↦ if i=j then 0 else c) =
      c/2*((weightMass d)^2 - ∑ i, d i^2) := by
  have he : (fun i j ↦ if i=j then (0:ℝ) else c) =
      (fun i j : V ↦ c - if i=j then c else 0) := by
    funext i j
    split <;> simp_all
  rw [he]
  have hdiag : weightSum d d (fun i j ↦ if i=j then c else 0) =
      c * ∑ i, d i^2 := by
    unfold weightSum
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro b hb hbi
      simp [Ne.symm hbi]
    · simp
  have hsplit : weightSum d d (fun i j : V ↦ c - if i=j then c else 0) =
      weightSum d d (fun _ _ ↦ c) - weightSum d d (fun i j ↦ if i=j then c else 0) := by
    unfold weightSum
    simp only [mul_sub, Finset.sum_sub_distrib]
  unfold weightedNumerator
  rw [hsplit, weightSum_const, hdiag]
  ring

theorem clique_numerator (m : ℕ) :
    weightedNumerator (cliqueDegree m) (cliqueResistance m) =
      inside ((m:ℝ)+1) := by
  unfold cliqueResistance
  rw [uniform_offdiag_numerator, clique_mass, clique_square_mass]
  unfold inside
  ring

theorem sum_fin_cast (n : ℕ) :
    (∑ i : Fin n, (i.val:ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, zero_add]
    rw [ih]
    ring

/-- Twice the unweighted sum of all unordered distances along the corridor. -/
def pathDistanceSum (n : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |(i.val:ℝ)-(j.val:ℝ)|

theorem path_distance_sum (n : ℕ) :
    pathDistanceSum n = (n:ℝ)*((n:ℝ)+1)*((n:ℝ)-1)/3 := by
  induction n with
  | zero => simp [pathDistanceSum]
  | succ n ih =>
    unfold pathDistanceSum at ⊢
    rw [Fin.sum_univ_succ]
    have first :
        (∑ j : Fin (n+1), |((0 : Fin (n+1)).val:ℝ)-(j.val:ℝ)|) =
          ((n:ℝ)+1)*n/2 := by
      have pos (j : Fin (n+1)) : |(j.val:ℝ)|=(j.val:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub, abs_neg, pos]
      rw [sum_fin_cast]
      push_cast
      ring
    rw [first]
    have rest :
        (∑ i : Fin n, ∑ j : Fin (n+1), |(i.succ.val:ℝ)-(j.val:ℝ)|) =
          (∑ i : Fin n, ((i.val:ℝ)+1)) + pathDistanceSum n := by
      have inner (i : Fin n) :
          (∑ j : Fin (n+1), |(i.succ.val:ℝ)-(j.val:ℝ)|) =
            (i.val:ℝ)+1 + ∑ j : Fin n, |(i.val:ℝ)-(j.val:ℝ)| := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
          sub_zero, abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ)+1)]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        ring
      simp_rw [inner, Finset.sum_add_distrib]
      rfl
    rw [rest, ih]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    rw [sum_fin_cast]
    ring

/-- All internal corridor vertices have degree two. -/
theorem path_numerator (I : ℕ) :
    weightedNumerator (fun _ : Fin I ↦ 2) (fun i j ↦ |(i.val:ℝ)-(j.val:ℝ)|) =
      (2/3:ℝ)*I*(I+1)*((I:ℝ)-1) := by
  unfold weightedNumerator weightSum
  have h :
      (∑ i : Fin I, ∑ j : Fin I, (2:ℝ)*2*|(i.val:ℝ)-(j.val:ℝ)|) =
        4 * pathDistanceSum I := by
    unfold pathDistanceSum
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h, path_distance_sum]
  ring

#print axioms clique_numerator
#print axioms path_numerator
end
end KiwiLean.S0007
