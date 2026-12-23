import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# S0141: Lassak's simplex-cycle inequality — basic objects

The cyclic edge family `e i = v_{i+1} - v_i` of a `(d+1)`-tuple of points in `ℝ^d`,
the determinantal `d`-volume of the simplex they span, and the nonvanishing of the
cyclic edges of a nondegenerate simplex. See `formalization/S0141-SCOPE.md`.
-/

namespace KiwiLean.S0141

open Finset Matrix

noncomputable section

variable {d : ℕ}

abbrev Pt (d : ℕ) := Fin d → ℝ

def edgeMatrix (e : Fin (d+1) → Pt d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c => e (Fin.succ c) r

def edgeVolume (e : Fin (d+1) → Pt d) : ℝ :=
  |(edgeMatrix e).det| / (d.factorial : ℝ)

def simplexVolume (v : Fin (d+1) → Pt d) : ℝ :=
  |(Matrix.of fun (r : Fin d) (c : Fin d) => v (Fin.succ c) r - v 0 r).det| /
    (d.factorial : ℝ)
def edgeOf {α : Type*} [Sub α] (v : Fin (d+1) → α) (i : Fin (d+1)) : α :=
  v (finRotate (d+1) i) - v i

theorem sum_edgeOf (v : Fin (d+1) → Pt d) : ∑ i, edgeOf v i = 0 := by
  have h := Equiv.sum_comp (finRotate (d+1)) v
  simp only [edgeOf, Finset.sum_sub_distrib, h, sub_self]
lemma edgeOf_ne_zero (hd : 0 < d) (v : Fin (d+1) → Pt d)
    (hnd : (Matrix.of fun (r : Fin d) (c : Fin d) => v (Fin.succ c) r - v 0 r).det ≠ 0)
    (i : Fin (d+1)) : edgeOf v i ≠ 0 := by
  classical
  have _ : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd⟩
  intro hi
  apply hnd
  rcases Fin.eq_zero_or_eq_succ i with h0 | ⟨c, rfl⟩
  · subst h0
    refine Matrix.det_eq_zero_of_column_eq_zero 0 (fun r => ?_)
    have h2 : (finRotate (d+1) (0 : Fin (d+1))) = 1 := finRotate_apply_zero
    have h3 : (1 : Fin (d+1)) = Fin.succ (0 : Fin d) := by ext; simp
    have hr := congrFun hi r
    simp only [edgeOf, Pi.zero_apply, h2, h3] at hr
    simp only [Matrix.of_apply]
    simpa using hr
  · by_cases hlt : (c:ℕ) + 1 < d
    · -- columns `c` and `c+1` coincide
      set c' : Fin d := ⟨(c:ℕ)+1, hlt⟩ with hc'
      have hrot : finRotate (d+1) (Fin.succ c) = Fin.succ c' := by
        have h := finRotate_of_lt (n := d) (k := (c:ℕ)+1) hlt
        have e1 : (Fin.succ c : Fin (d+1)) = ⟨(c:ℕ)+1, by omega⟩ := rfl
        have e2 : (Fin.succ c' : Fin (d+1)) = ⟨(c:ℕ)+1+1, by omega⟩ := rfl
        rw [e1, e2]
        exact h
      have hne : c ≠ c' := by
        intro h
        have hv : (c:ℕ) = (c':ℕ) := Fin.ext_iff.mp h
        simp only [hc'] at hv
        omega
      refine Matrix.det_zero_of_column_eq hne (fun r => ?_)
      have hr := congrFun hi r
      simp only [edgeOf, hrot, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at hr
      simp only [Matrix.of_apply]
      rw [hr]
    · -- the last edge
      have hlast : (c:ℕ) + 1 = d := by
        have := c.isLt; omega
      have hc : Fin.succ c = (Fin.last d : Fin (d+1)) := by
        ext; simp [Fin.val_succ, hlast]
      refine Matrix.det_eq_zero_of_column_eq_zero c (fun r => ?_)
      have hr := congrFun hi r
      simp only [edgeOf, hc, finRotate_last, Pi.zero_apply] at hr
      simp only [Matrix.of_apply]
      rw [hc]
      simp only [Pi.sub_apply] at hr
      linarith [hr]

end
end KiwiLean.S0141

#print axioms KiwiLean.S0141.edgeOf_ne_zero
#print axioms KiwiLean.S0141.sum_edgeOf
