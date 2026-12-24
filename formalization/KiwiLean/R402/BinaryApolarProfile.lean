import KiwiLean.R402.NormalizedHilbert
import KiwiLean.R402.HyperplaneSequence
import KiwiLean.R401.ApolarAlgebra

/-!
# The actual Hilbert profile of a binary apolar form

R402 §2, equation (3). At the first homogeneous ideal relation the
Hilbert function is below the ambient size r+1. Weighted deletion
then forbids an upward step, since that step would consume at least
r+1 new weight against at most r available. The actual perfect apolar
trace reflects the full initial values, forcing the plateau between
them. The first relation is in the literal apolar ideal.
-/

namespace KiwiLean.R402.BinaryApolarProfile

open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient
open R402.HyperplaneSequence R402.NormalizedHilbert

noncomputable section

variable {K : Type*} [Field K] {k : ℕ}

/-- The true degree-r quotient dimension for two variables. -/
def binaryHilbert (top : H (Fin 2) K k →ₗ[K] K) (r : ℕ) : ℕ :=
  finrank K (quotientPiece (apolarIdeal top) r)

private theorem rank_partition (top : H (Fin 2) K k →ₗ[K] K) (r : ℕ) :
    binaryHilbert top r + finrank K (idealDegree (apolarIdeal top) r) = r+1 := by
  let _ : FiniteDimensional K (H (Fin 2) K r) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K r)
  have h := Submodule.finrank_quotient_add_finrank (idealDegree (apolarIdeal top) r)
  rw [homogeneous_finrank 1 K r,Nat.choose_one_right] at h
  exact h

theorem binary_ideal_ne_bot_iff (top : H (Fin 2) K k →ₗ[K] K) (r : ℕ) :
    idealDegree (apolarIdeal top) r ≠ ⊥ ↔ binaryHilbert top r < r+1 := by
  let _ : FiniteDimensional K (H (Fin 2) K r) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K r)
  have positive : 0 < finrank K (idealDegree (apolarIdeal top) r) ↔
      idealDegree (apolarIdeal top) r ≠ ⊥ :=
    (Module.finrank_pos_iff (R := K) (M := ↥(idealDegree (apolarIdeal top) r))).trans
      Submodule.nontrivial_iff_ne_bot
  have partition := rank_partition top r
  rw [← positive]
  omega

private theorem capacity (top : H (Fin 2) K k →ₗ[K] K) (r : ℕ) : binaryHilbert top r ≤ r+1 := by
  have h := rank_partition top r
  omega

private theorem symmetry (top : H (Fin 2) K k →ₗ[K] K) {r : ℕ} (inside : r≤k) :
    binaryHilbert top (k-r) = binaryHilbert top r := by
  simpa only [binaryHilbert,grade_finrank] using grade_symmetry top inside

private theorem at_zero (top : H (Fin 2) K k →ₗ[K] K) (nonzero : top≠0) :
    binaryHilbert top 0 = 1 := by
  have sym := symmetry top (r:=0) (Nat.zero_le _)
  rw [Nat.sub_zero] at sym
  rw [← sym,binaryHilbert,← grade_finrank,grade_top_dimension top nonzero]

private theorem above_socle (top : H (Fin 2) K k →ₗ[K] K) {r : ℕ} (above : k<r) :
    binaryHilbert top r = 0 := by
  rw [binaryHilbert,← grade_finrank,grade_above top above,finrank_bot]

private theorem exists_missing_degree (top : H (Fin 2) K k →ₗ[K] K) :
    ∃ r, binaryHilbert top r < r+1 := by
  refine ⟨k+1,?_⟩
  rw [above_socle top (by omega)]
  omega

/-- First degree in which the actual binary apolar ideal is nonzero. -/
def firstBinaryOrder (top : H (Fin 2) K k →ₗ[K] K) : ℕ := by
  classical
  exact Nat.find (exists_missing_degree top)

theorem first_binary_missing (top : H (Fin 2) K k →ₗ[K] K) :
    binaryHilbert top (firstBinaryOrder top) < firstBinaryOrder top+1 := by
  classical
  exact Nat.find_spec (exists_missing_degree top)

theorem binary_full_before_first (top : H (Fin 2) K k →ₗ[K] K) {r : ℕ}
    (earlier : r < firstBinaryOrder top) : binaryHilbert top r = r+1 := by
  classical
  have noEarlier := Nat.find_min (exists_missing_degree top) earlier
  exact le_antisymm (capacity top r) (Nat.le_of_not_gt noEarlier)

/-- Losing even one degree-r monomial forces the binary Hilbert
sequence to stop increasing. The weighted double count supplies the
same highest-letter obstruction used by the paper. -/
theorem binary_adjacent_drop (top : H (Fin 2) K k →ₗ[K] K) {r : ℕ}
    (missing : binaryHilbert top r ≤ r) : binaryHilbert top (r+1) ≤ binaryHilbert top r := by
  have wt : (r+1)*binaryHilbert top (r+1) ≤ (r+2)*binaryHilbert top r :=
    weighted_adjacent_hilbert (n:=1) (apolarIdeal top) r
  let a := binaryHilbert top r
  let b := binaryHilbert top (r+1)
  change (r+1)*b ≤ (r+2)*a at wt
  change a≤r at missing
  change b≤a
  by_contra! increases
  have tooMuch : (r+1)*(a+1) ≤ (r+1)*b := Nat.mul_le_mul_left _ (by omega)
  have impossible : (r+2)*a < (r+1)*(a+1) := calc
    (r+2)*a = (r+1)*a+a := by ring
    _ < (r+1)*a+(r+1) := Nat.add_lt_add_left (by omega) _
    _ = (r+1)*(a+1) := by ring
  exact (not_lt_of_ge (tooMuch.trans wt)) impossible

private theorem tail_small (top : H (Fin 2) K k →ₗ[K] K) {r : ℕ} (tail : firstBinaryOrder top≤r) :
    binaryHilbert top r ≤ firstBinaryOrder top := by
  induction r, tail using Nat.le_induction with
  | base =>
    have low := first_binary_missing top
    omega
  | succ r hr ih =>
    exact (binary_adjacent_drop top (ih.trans hr)).trans ih

theorem binary_tail_antitone (top : H (Fin 2) K k →ₗ[K] K) :
    AntitoneOn (binaryHilbert top) (Set.Ici (firstBinaryOrder top)) :=
  antitoneOn_nat_Ici_of_succ_le
    (fun _ hr => binary_adjacent_drop top ((tail_small top hr).trans hr))

/-- The complete formula (3), with the exact least nonzero degree
of the apolar ideal and the (k+2)/2 cutoff, for an actual binary form. -/
theorem binary_first_order_profile (top : H (Fin 2) K k →ₗ[K] K) (nonzero : top≠0) :
    let b := firstBinaryOrder top
    0 < b ∧ 2*b≤k+2 ∧
      idealDegree (apolarIdeal top) b ≠ ⊥ ∧
      (∀ r<b, idealDegree (apolarIdeal top) r = ⊥) ∧
      ∀ r≤k, binaryHilbert top r = min (r+1) (min b (k-r+1)) := by
  classical
  let b := firstBinaryOrder top
  have missing : binaryHilbert top b < b+1 := first_binary_missing top
  have positive : 0<b := by
    by_contra! bZero
    have eq : b=0 := by omega
    rw [eq,at_zero top nonzero] at missing
    omega
  have before {r : ℕ} (hr : r<b) : binaryHilbert top r = r+1 :=
    binary_full_before_first top hr
  have within : b≤k+1 := Nat.find_min' (exists_missing_degree top)
    (by rw [above_socle top (by omega)]; omega)
  have bottom : binaryHilbert top (b-1) = b := by
    rw [before (by omega)]
    omega
  have symBottom : binaryHilbert top (k-(b-1)) = b :=
    (symmetry top (by omega : b-1≤k)).trans bottom
  have twice : 2*b≤k+2 := by
    have cap := capacity top (k-(b-1))
    rw [symBottom] at cap
    omega
  refine ⟨positive,twice,(binary_ideal_ne_bot_iff top b).mpr missing,?_,?_⟩
  · intro r earlier
    by_contra no
    have drop := (binary_ideal_ne_bot_iff top r).mp no
    rw [before earlier] at drop
    omega
  · intro r hr
    by_cases early : r<b
    · rw [before early,min_eq_left (by omega : r+1 ≤ min b (k-r+1))]
    · by_cases late : k-r<b
      · rw [← symmetry top hr,before late, min_eq_right (by omega : k-r+1≤b),
          min_eq_right (by omega : k-r+1≤r+1)]
      · have upper : binaryHilbert top r≤b := tail_small top (by omega)
        have lower : b ≤ binaryHilbert top r := by
          rw [← symBottom]
          exact binary_tail_antitone top (by omega : b≤r) (by omega : b≤k-(b-1)) (by omega)
        rw [le_antisymm upper lower,min_eq_left (by omega : b≤k-r+1),
          min_eq_right (by omega : b≤r+1)]

end

end KiwiLean.R402.BinaryApolarProfile
