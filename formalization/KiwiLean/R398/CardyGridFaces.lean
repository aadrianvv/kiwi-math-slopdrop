import KiwiLean.R398.CardyGridCoordinates

/-!
# The two triangular cells in every axial parallelogram

The closed cells cover the plane. Away from the three integer line
families a point is in a strict cell, so a fixed affine formula works
on a neighborhood.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def offGrid (z : ℂ) : Prop :=
  (∀ n : ℤ, X z ≠ n) ∧ (∀ n : ℤ, Y z ≠ n) ∧ (∀ n : ℤ, X z + Y z ≠ n)

theorem covered (z : ℂ) : ∃ f : Face, f.Closed z := by
  let p : Site := (⌊X z⌋,⌊Y z⌋)
  have xl : (p.1:ℝ) ≤ X z := Int.floor_le _
  have yl : (p.2:ℝ) ≤ Y z := Int.floor_le _
  have xr : X z < p.1 + (1:ℝ) := Int.lt_floor_add_one _
  have yr : Y z < p.2 + (1:ℝ) := Int.lt_floor_add_one _
  rcases le_total (X z - p.1 + (Y z - p.2)) 1 with lo|hi
  · refine ⟨⟨p,true⟩,?_⟩
    simp only [Face.Closed,Face.u,Face.v,Face.σ,ite_true,one_mul]
    exact ⟨sub_nonneg.mpr xl,sub_nonneg.mpr yl,lo⟩
  · refine ⟨⟨(p.1+1,p.2+1),false⟩,?_⟩
    simp only [Face.Closed,Face.u,Face.v,Face.σ,Bool.false_eq_true,ite_false,Int.cast_add,Int.cast_one]
    exact ⟨by linarith,by linarith,by linarith⟩

namespace Face

variable {f : Face} {z : ℂ}

theorem Strict.closed (h : f.Strict z) : f.Closed z := ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem strict_open (f : Face) : IsOpen {z | f.Strict z} := by
  have x : Continuous f.u := by unfold u;fun_prop
  have y : Continuous f.v := by unfold v;fun_prop
  exact (isOpen_lt continuous_const x).inter
    ((isOpen_lt continuous_const y).inter (isOpen_lt (x.add y) continuous_const))

theorem Closed.strict (h : f.Closed z) (off : offGrid z) : f.Strict z := by
  refine ⟨h.1.lt_of_ne ?_,h.2.1.lt_of_ne ?_,h.2.2.lt_of_ne ?_⟩
  · intro eq
    have ne : f.σ ≠ 0 := by unfold σ;split <;> norm_num
    exact off.1 f.p.1 (sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left ne))
  · intro eq
    have ne : f.σ ≠ 0 := by unfold σ;split <;> norm_num
    exact off.2.1 f.p.2 (sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left ne))
  · intro eq
    unfold u v σ at eq
    split at eq
    · apply off.2.2 (f.p.1+f.p.2+1)
      push_cast
      linarith
    · apply off.2.2 (f.p.1+f.p.2-1)
      push_cast
      linarith

end Face

theorem strict_cover {z : ℂ} (reg : offGrid z) : ∃ f : Face, f.Strict z := by
  obtain ⟨f,h⟩ := covered z
  exact ⟨f,h.strict reg⟩

def shape (x y : ℝ) := max |x| (max |y| |x+y|)
def hat (q : Site) (z : ℂ) := max 0 (1-shape (X z-q.1) (Y z-q.2))

theorem hat_cont (q : Site) : Continuous (hat q) := by
  unfold hat shape
  fun_prop

theorem shape_neg (x y : ℝ) : shape (-x) (-y) = shape x y := by
  rw [shape,← neg_add,abs_neg,abs_neg,abs_neg,shape]

namespace Face

variable (f : Face)

def dx (q : Site) : ℤ := if f.up then q.1-f.p.1 else f.p.1-q.1
def dy (q : Site) : ℤ := if f.up then q.2-f.p.2 else f.p.2-q.2

theorem hat_eq (q : Site) (z : ℂ) :
    hat q z = max 0 (1-shape (f.u z-f.dx q) (f.v z-f.dy q)) := by
  unfold u v σ dx dy hat
  split
  · simp only [Int.cast_sub,one_mul,sub_sub_sub_cancel_right]
  · simp only [Int.cast_sub]
    rw [show -(1:ℝ)*(X z-f.p.1) - (f.p.1-q.1) = -(X z-q.1) by ring,
      show -(1:ℝ)*(Y z-f.p.2) - (f.p.2-q.2) = -(Y z-q.2) by ring,shape_neg]

end Face
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
