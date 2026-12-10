import KiwiLean.Wave3_7Prescription
import KiwiLean.Wave3_7Cut

/-! The signed lattice count before convex grafting, with the penultimate cut
included. Each term counts actual integer points for every dilation. -/
namespace KiwiLean.Wave3_7
open Finset Polynomial
noncomputable section

private theorem list_count_eq {d : ℕ} (L : List (LowerPackage d)) (k : ℕ) :
    (L.map fun B => B.count k).sum =
      ((L.map fun (B : LowerPackage d) => B.caps.ordinary).sum).eval (k:ℚ) +
      ∑ j ∈ range (d+1), (k:ℚ)^j*(L.map fun B => B.coefficient j k).sum := by
  induction L with
  | nil => simp
  | cons B L ih =>
    simp only [List.map_cons,List.sum_cons,eval_add,B.count_eq,ih,mul_add,sum_add_distrib]
    ring

/-- For *any* positive prescribed periods in dimension d+2, an explicit finite
signed sum of actual wedge and strict-corner lattice counts has every requested
minimal period below the leading degree. All negative terms are copies of
the separately identified penultimate cut. The ordinary polynomial may absorb
constant shifts without affecting the period test. -/
theorem signed_count_periods (d : ℕ) (target : ℕ → ℕ) (hp : ∀ j≤d+1, 0<target j) :
    ∃ (L : List (LowerPackage d)) (cuts : List ℕ) (D : ℕ) (Q : ℚ[X]) (F : ℕ → ℕ → ℚ),
      (∀ m ∈ cuts, 0<m) ∧ 0<D ∧
      (∀ k, (L.map fun B => B.count k).sum -
          (D:ℚ)*(cuts.map fun m => (Nat.card (StrictCut (d+2) (target (d+1)) (m*k)):ℚ)).sum =
        Q.eval (k:ℚ) + ∑ j ∈ range (d+2), (k:ℚ)^j*F j k) ∧
      ∀ j≤d+1, ∀ t, (∀ k : ℕ, F j (k+t) = F j k) ↔ target j ∣ t := by
  let p := target (d+1)
  have pp := hp (d+1) le_rfl
  let : NeZero p := ⟨pp.ne'⟩
  obtain ⟨cuts,H,lead,hcuts,hcount,hmin⟩ := balanced_cut_count (d+1) p
  let w := 1 + ∑ j ∈ range (d+2), target j
  have bound (j) (hj : j≤d+1) : target j≤w+1 := by
    have hh := single_le_sum (f := target) (s := range (d+2))
      (fun z _ => Nat.zero_le (target z)) (mem_range.mpr (show j<d+2 by omega))
    dsimp only [w]; omega
  obtain ⟨D,L,hD,hcorr⟩ := prescribe_lower_periods d p w pp (by dsimp [w]; omega)
    (bound _ le_rfl) (fun j g => -H j g) target (fun j hj => ⟨hp j (by omega),bound j (by omega)⟩)
  let F (j k : ℕ) := (D:ℚ)*(-H j (k.gcd p)) +
    (if j≤d then (L.map fun B => B.coefficient j k).sum else 0)
  let Q : ℚ[X] := (L.map fun (B : LowerPackage d) => B.caps.ordinary).sum-C ((D:ℚ)*lead)*X^(d+2)
  refine ⟨L,cuts,D,Q,F,hcuts,hD,?_,?_⟩
  · intro k
    rw [list_count_eq,hcount k]
    simp only [Q,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    rw [sum_range_succ (fun j => (k:ℚ)^j*F j k),
        sum_range_succ (fun j => (k:ℚ)^j*H j (k.gcd p))]
    have hh :
        ∑ j ∈ range (d+1), (k:ℚ)^j*F j k =
        -(D:ℚ)*(∑ j ∈ range (d+1), (k:ℚ)^j*H j (k.gcd p)) +
          ∑ j ∈ range (d+1), (k:ℚ)^j*(L.map fun B => B.coefficient j k).sum := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      simp only [F,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
      ring
    rw [hh]
    simp only [F,ite_eq_right (Nat.not_succ_le_self d),add_zero]
    ring
  · intro j hj t
    by_cases h : j≤d
    · obtain ⟨_,_,ht⟩ := hcorr j h
      simpa only [F,ite_eq_left h] using ht t
    · have hje : j=d+1 := by omega
      subst j
      have nz : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
      simpa [F,nz,p] using hmin t

#print axioms signed_count_periods
end
end KiwiLean.Wave3_7
