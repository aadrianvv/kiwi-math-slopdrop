import KiwiLean.R404.Dec25CorridorSlitRectangles
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Any nondegenerate rectangle with four moving rounded lattice faces
lies between two *fixed, homothetic* continuum rooms for each prescribed
positive slack. This is purely geometric, and includes the arbitrary
rounding convention of the leaf cut. The ambient axial-to-Euclidean
linear map commutes with the homothety. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter
open scoped Topology

def roomInterval (c h s : ℝ) : Set ℝ := Ioo (c-s*h) (c+s*h)

theorem one_axis_rooms (R : ℕ→ℝ) (rp : ∀n,0<R n) (l u : ℕ→ℤ) (c h : ℝ) (hp : 0<h)
    (lc : Tendsto (fun n=>(l n:ℝ)/R n) atTop (𝓝 (c-h)))
    (uc : Tendsto (fun n=>(u n:ℝ)/R n) atTop (𝓝 (c+h)))
    (τ : ℝ) (tp : 0<τ) :
    ∀ᶠ n in atTop, ∀z:ℤ, ((z:ℝ)/R n ∈ roomInterval c h (1-τ) → l n ≤ z ∧ z ≤ u n) ∧
      (l n ≤ z ∧ z ≤ u n → (z:ℝ)/R n ∈ roomInterval c h (1+τ)) := by
  have pos:=mul_pos tp hp
  filter_upwards [lc.eventually_lt_const (show c-h<c-(1-τ)*h by nlinarith),
    uc.eventually_const_lt (show c+(1-τ)*h<c+h by nlinarith),
    lc.eventually_const_lt (show c-(1+τ)*h<c-h by nlinarith),
    uc.eventually_lt_const (show c+h<c+(1+τ)*h by nlinarith)] with n a b e f z
  constructor
  · intro hit
    have left := (div_lt_div_iff_of_pos_right (rp n)).mp (a.trans hit.1)
    have right := (div_lt_div_iff_of_pos_right (rp n)).mp (hit.2.trans b)
    exact ⟨by exact_mod_cast left.le,by exact_mod_cast right.le⟩
  · rintro ⟨left,right⟩
    exact ⟨e.trans_le ((div_le_div_iff_of_pos_right (rp n)).mpr (by exact_mod_cast left)),
      ((div_le_div_iff_of_pos_right (rp n)).mpr (by exact_mod_cast right)).trans_lt f⟩

def roomAt (c h : ℝ×ℝ) (s : ℝ) : Set (ℝ×ℝ) :=
  roomInterval c.1 h.1 s ×ˢ roomInterval c.2 h.2 s

def axialAt (R : ℝ) (z : Site) : ℝ×ℝ := ((z.1:ℝ)/R,(z.2:ℝ)/R)

theorem bracket_leaf (R : ℕ→ℝ) (rp : ∀n,0<R n) (V : ℕ→Rect) (c h : ℝ×ℝ)
    (hx : 0<h.1) (hy : 0<h.2)
    (xl : Tendsto (fun n=>((V n).xlo:ℝ)/R n) atTop (𝓝 (c.1-h.1)))
    (xh : Tendsto (fun n=>((V n).xhi:ℝ)/R n) atTop (𝓝 (c.1+h.1)))
    (yl : Tendsto (fun n=>((V n).ylo:ℝ)/R n) atTop (𝓝 (c.2-h.2)))
    (yh : Tendsto (fun n=>((V n).yhi:ℝ)/R n) atTop (𝓝 (c.2+h.2)))
    (τ : ℝ) (tp : 0<τ) :
    ∀ᶠ n in atTop, axialAt (R n) ⁻¹' roomAt c h (1-τ) ⊆ (V n).sites ∧
                       (V n).sites ⊆ axialAt (R n) ⁻¹' roomAt c h (1+τ) := by
  filter_upwards [one_axis_rooms R rp _ _ _ _ hx xl xh τ tp,one_axis_rooms R rp _ _ _ _ hy yl yh τ tp] with n a b
  constructor
  · intro z inz
    have x := (a z.1).1 inz.1
    have y := (b z.2).1 inz.2
    exact ⟨x.1,x.2,y.1,y.2⟩
  · rintro z ⟨x1,x2,y1,y2⟩
    exact ⟨(a z.1).2 ⟨x1,x2⟩,(b z.2).2 ⟨y1,y2⟩⟩

#print axioms bracket_leaf
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
