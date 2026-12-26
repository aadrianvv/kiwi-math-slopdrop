import KiwiLean.R404.RingRoughPaintLines

/-! One common rounding for all equal coordinate values. The centers
are rounded with the coarse scale, while radii are rounded with the
fine one. Opposite faces use different integer offsets. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {γ δ : ℝ} {V : Finset ℝ}

theorem thickness_rate (dp : 0 < δ) :
    Slope (fun n => (thickness δ n:ℤ)) δ := by
  have eq (n) : (thickness δ n:ℤ) = ⌊δ*meshRadius n⌋ :=
    Int.natCast_floor_eq_floor (mul_nonneg dp.le (mesh_pos n).le)
  simp only [eq]
  exact Slope.floor δ

def faceLevel (γ δ : ℝ) (i : ↥V × Bool) :=
  if i.2 then i.1.val*γ + δ else i.1.val*γ - δ

def faceLine (γ : ℝ) (r : ℕ → ℕ) (i : ↥V × Bool) : Level := fun n =>
  if i.2 then ⌊scale γ n * i.1.val⌋ + (r n:ℤ)
  else ⌊scale γ n * i.1.val⌋ - (r n:ℤ) - 1

def FacesApart (γ δ : ℝ) (V : Finset ℝ) :=
  ∀ x ∈ V, ∀ y ∈ V, x*γ+δ ≠ y*γ-δ

def faceSystem (gp : 0 < γ) {r : ℕ → ℕ} (h : Slope (fun n => (r n:ℤ)) δ)
    (ne : FacesApart γ δ V) : Insertion (↥V × Bool) where
  loc := faceLevel γ δ
  line := faceLine γ r
  rate := by
    rintro ⟨x,_ | _⟩
    · change Slope (fun n => ⌊scale γ n * x.val⌋ - (r n:ℤ) - 1) (x.val*γ - δ)
      simpa only [sub_eq_add_neg] using
        ((point_rate gp x.val).minus h).add (-1)
    exact (point_rate gp x.val).plus h
  split := by
    rintro ⟨⟨x,hx⟩,_ | _⟩ ⟨⟨y,hy⟩,_ | _⟩ eq <;> simp only [faceLevel,
      Bool.false_eq_true,ite_false,ite_true] at eq
    · have e := mul_right_cancel₀ gp.ne' (sub_left_inj.mp eq)
      subst y; rfl
    · exact (ne y hy x hx eq.symm).elim
    · exact (ne x hx y hy eq).elim
    have e := mul_right_cancel₀ gp.ne' (add_right_cancel eq)
    subst y; rfl

theorem face_box (L : Lines) (gp : 0 < γ) {r : ℕ → ℕ}
    (h : Slope (fun n => (r n:ℤ)) δ) (ne : FacesApart γ δ V) {z : ℝ × ℝ}
    (xh : z.1 ∈ V) (yh : z.2 ∈ V) :
    Stamped ((faceSystem gp h ne).extend L) (box (fun n => latticeFloorSite (scale γ n) z) r) := by
  have yes := (faceSystem gp h ne).exact_at L
  simp only [Stamped,box,single,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  exact ⟨yes (⟨_,xh⟩,false),yes (⟨_,xh⟩,true),yes (⟨_,yh⟩,false),yes (⟨_,yh⟩,true)⟩

#print axioms face_box
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
