import KiwiLean.R412.LPArithmetic

/-!
# R412: the common denominator of the homogeneous input

Use one product of the original coefficient denominators. Each
strict row adds only the common dyadic slack denominator and the
common dyadic normalization denominator. These factors are bounds
in the proof, not data that a user must supply.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

variable {ι : Type*} {m s d : ℕ} {P : System ι m}

def packedRow (P : System ι m) (i : ι) := pack (P.rhs i) (P.row i)

lemma packed_short (hs : P.bits s) (i : ι) (j : Fin (m+1)) :
    Short s (packedRow P i j) := by
  cases j using Fin.cases with
  | zero => simpa [packedRow,pack] using (hs i).1
  | succ j => simpa [packedRow,pack] using (hs i).2 j

lemma unit_clears (d : ℕ) (i j : Fin m) : Clears d (unit i j) := by
  unfold unit
  split
  · exact ⟨d,by simp⟩
  · exact Clears.zero _

lemma margin_clears (b : ℕ) : Clears (2^b) (margin b) := by
  refine ⟨1,?_⟩
  unfold margin
  push_cast
  field_simp

lemma affine_clears (h : ∀ i, Fixed d (packedRow P i)) (b : ℕ) (i : Row ι m) :
    Fixed (d*2^b) (affine P (margin b) i) := by
  intro j
  rcases i with i|i|i
  · cases j using Fin.cases with
    | zero =>
      have hr : Clears d (P.rhs i) := by simpa [packedRow,pack] using h i 0
      simp only [affine,pack,Fin.cons_zero]
      exact (hr.bump (dvd_mul_right ..)).add ((margin_clears b).bump (dvd_mul_left ..))
    | succ j =>
      have hr : Clears d (P.row i j) := by simpa [packedRow,pack] using h i j.succ
      simp only [affine,pack,Fin.cons_succ,mult,neg_mul]
      exact Clears.neg (by simpa using (hr.times 2).bump (dvd_mul_right d (2^b)))
  · rw [affine]
    split
    · exact unit_clears ..
    rw [Pi.add_apply,mult]
    exact Clears.add (by simpa using (unit_clears (d*2^b) 0 j).times 2) (unit_clears ..)
  rw [affine]
  split
  · exact unit_clears ..
  rw [Pi.sub_apply,mult,sub_eq_add_neg]
  exact Clears.add (by simpa using (unit_clears (d*2^b) 0 j).times 2) (unit_clears _ _ _).neg

variable [Fintype ι]

def matrixBits (m n s : ℕ) := s*(m+1)*n + (slackBits m n s + 1) + (s+2+(m+1))

theorem input_grid (hs : P.bits s) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^matrixBits m (Fintype.card ι) s ∧
      ∀ i, Fixed d (matrix P s i) := by
  let r (i : ι) := ∏ j, (packedRow P i j).den
  let D := ∏ i, r i
  have hd : 0 < D := prod_pos fun i _ => prod_pos fun j _ => (packedRow P i j).den_pos
  have hh (i : ι) : r i ≤ 2^(s*(m+1)) := by
    rw [pow_mul]
    simpa [r] using prod_le_prod (s := univ) (f := fun j => (packedRow P i j).den)
      (g := fun _ => 2^s) (fun j _ => (packed_short hs i j).1)
  have he : D ≤ 2^(s*(m+1)*Fintype.card ι) := by
    rw [pow_mul]
    simpa [D] using prod_le_prod (s := univ) (f := r) (g := fun _ => 2^(s*(m+1)))
      (fun i _ => hh i)
  have hx (i : ι) : Fixed D (packedRow P i) := by
    intro j
    have hu : (packedRow P i j).den ∣ r i := dvd_prod_of_mem _ (mem_univ j)
    exact Clears.bump ⟨_,Rat.mul_den_eq_num _⟩ (hu.trans (dvd_prod_of_mem _ (mem_univ i)))
  let b := slackBits m (Fintype.card ι) s + 1
  refine ⟨(D * 2^b) * 2^(s+2+(m+1)),by positivity,?_,?_⟩
  · conv_rhs => rw [matrixBits,pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
  intro i j
  rw [matrix,mult,mul_comm (margin _)]
  exact (affine_clears hx b i j).mul (margin_clears _)

#print axioms input_grid
end KiwiLean.R412.Adaptive.ExactLP
