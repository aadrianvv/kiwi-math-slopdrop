import KiwiLean.R552.VacancyMoments

/-!
# Single-edge completion counts as vacancy moments

The two cases are a deletion at each of two sites, and two deletions
on the same side of one site. All equalities are for ordinary counts.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Nat
namespace KiwiLean.R552.Sparse

variable {q d : ℕ}

private def side (d : ℕ) (u j : Fin q → ℕ) : ℝ :=
  ∏ i, ((d-u i).choose (j i) : ℝ)

private lemma one_choose (hd : 0 < d) (k : ℕ) :
    (d : ℝ) * ((d-1).choose k : ℝ) = ((d : ℝ)-k) * d.choose k := by
  by_cases hk : k ≤ d
  · have h := Nat.choose_mul_succ_eq (d-1) k
    rw [Nat.sub_add_cancel hd] at h
    rw [← Nat.cast_sub hk,mul_comm,mul_comm (((d-k : ℕ) : ℝ))]
    exact_mod_cast h
  · simp [Nat.choose_eq_zero_of_lt (by omega : d-1 < k),Nat.choose_eq_zero_of_lt (by omega : d < k)]

private lemma side_bump (hd : 0 < d) (a : Fin q) (j : Fin q → ℕ) :
    d * side d (bump a) j = vac d j a * side d 0 j := by
  rw [side,side,← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase univ
    (fun i => ((d-(0 : Fin q → ℕ) i).choose (j i) : ℝ)) (mem_univ a)]
  simp only [← mul_assoc,bump,ite_true,Pi.zero_apply,Nat.sub_zero]
  rw [one_choose hd,vac]
  congr 1
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

private lemma side_double (hd : 2 ≤ d) (a : Fin q) (j : Fin q → ℕ) :
    (d : ℝ)*(d-1) * side d (bump a + bump a) j =
      (vac d j a * (vac d j a - 1)) * side d 0 j := by
  have hh : (d : ℝ)*(d-1) * ((d-(1+1)).choose (j a) : ℝ) =
      vac d j a * (vac d j a - 1) * (d.choose (j a) : ℝ) := by
    have h := one_choose (d := d-1) (by omega) (j a)
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one, Nat.sub_sub] at h
    rw [mul_assoc,h,mul_left_comm,one_choose (by omega : 0 < d)]
    unfold vac
    ring
  rw [side,side,← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase univ
    (fun i => ((d-(0 : Fin q → ℕ) i).choose (j i) : ℝ)) (mem_univ a)]
  simp only [← mul_assoc,Pi.add_apply,bump,ite_true,Pi.zero_apply,Nat.sub_zero]
  rw [hh]
  congr 1
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

private lemma rect_factored (d : ℕ) (u v j : Fin q → ℕ) :
    (∏ i, (rect d (u i) (v i) (j i) : ℝ)) =
      side d u j * side d v j * ∏ i, ((j i)! : ℝ) := by
  simp [rect,side,prod_mul_distrib]

private lemma mass_factored (d : ℕ) (j : Fin q → ℕ) :
    mass d j = side d 0 j * side d 0 j * ∏ i, ((j i)! : ℝ) :=
  rect_factored d 0 0 j

/-- This covers an actual block edge (`a=b`) and a prescribed edge
between distinct blocks (`a≠b`). -/
theorem single_pair (hd : 0 < d) (k : ℕ) (a b : Fin q) :
    (d : ℝ)^2 * completions d (bump a) (bump b) k = mixed d k a b := by
  rw [completions,mixed,law,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_prod,rect_factored,mass_factored]
  calc
    _ = (d * side d (bump a) j) * (d * side d (bump b) j) * ∏ i, ((j i)! : ℝ) := by ring
    _ = _ := by rw [side_bump hd,side_bump hd]; ring

/-- A prescribed edge within one side of a single block. -/
theorem single_same (hd : 2 ≤ d) (k : ℕ) (a : Fin q) :
    (d : ℝ)*(d-1) * completions d (bump a + bump a) 0 k =
      second d k a - first d k a := by
  rw [completions,second,first,← law_sub,law,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_prod,rect_factored,mass_factored]
  calc
    _ = ((d : ℝ)*(d-1) * side d (bump a + bump a) j) *
        side d 0 j * ∏ i, ((j i)! : ℝ) := by ring
    _ = _ := by rw [side_double hd]; ring

theorem swap_sites (d k : ℕ) (u v : Fin q → ℕ) : completions d u v k = completions d v u k := by
  unfold completions
  exact sum_congr rfl fun _ _ => prod_congr rfl fun _ _ => by rw [rect,rect,mul_comm ((d- _).choose _)]

theorem distinct_sites (d k : ℕ) {a b : Fin q} (hab : a ≠ b) :
    completions d (bump a+bump b) 0 k = completions d (bump a) (bump b) k := by
  unfold completions
  refine sum_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  by_cases hi : i = a
  · subst i; simp [bump,hab]
  · simp [bump,hi,rect,mul_comm]

#print axioms single_pair
#print axioms single_same
end KiwiLean.R552.Sparse
