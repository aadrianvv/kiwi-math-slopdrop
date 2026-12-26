import KiwiLean.R404.RingRoughPaintAxis

/-! Every row position is an integer multiple of one rounded
width relative to its marked center. Avoiding countably many
choices of the physical width works for all subdivisions at once. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {γ e a : ℝ} {k m : ℕ} {z : ℝ × ℝ}

def anchors (γ e : ℝ) (z : ℝ × ℝ) :=
  range (fun x : axial z => x.val*γ) ∪ range (faceLevel (V:=axial z) γ e)

def badWidths (γ e : ℝ) (z : ℝ × ℝ) : Set ℝ :=
  range fun i : ↥(axial z) × ↥(anchors γ e z) × ℤ × ℕ =>
    (i.2.1.val - i.1.val*γ)*(32*i.2.2.2)/(i.2.2.1:ℝ)

theorem widths_countable (γ e : ℝ) (z : ℝ × ℝ) : (badWidths γ e z).Countable := by
  have sm : (anchors γ e z).Countable :=
    (countable_range _).union (countable_range _)
  have : Countable ↥(anchors γ e z) := sm.to_subtype
  exact countable_range _

theorem width_ok (free : a ∉ badWidths γ e z) (mp : 4 ≤ m) {x t : ℝ}
    (hx : x ∈ axial z) (ht : t ∈ anchors γ e z) (q : ℤ)
    (eq : x*γ+q*(a/(32*m)) = t) : q = 0 := by
  by_contra bad
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have qn : (q:ℝ) ≠ 0 := by exact_mod_cast bad
  apply free
  refine ⟨(⟨x,hx⟩,⟨t,ht⟩,q,m),?_⟩
  change (t-x*γ)*(32*m)/(q:ℝ) = a
  rw [← eq,add_sub_cancel_left]
  field_simp

def gateLevel (γ a : ℝ) (m : ℕ) (i : ↥(axial z) × ℤ) := i.1.val*γ+i.2*(a/(32*m))

def gateSystem (gp : 0 < γ) (ap : 0 < a) (mp : 4 ≤ m) (free : a ∉ badWidths γ e z) :
    Insertion (↥(axial z) × ℤ) where
  loc := gateLevel γ a m
  line i n := ⌊scale γ n * i.1.val⌋ + i.2*gateWidth a m n
  rate i := (point_rate gp i.1.val).plus ((gate_rate ap mp).mul i.2)
  split := by
    rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ eq
    change x*γ+i*(a/(32*m)) = y*γ+j*(a/(32*m)) at eq
    have same := width_ok free mp hx (t:=y*γ) (.inl ⟨⟨y,hy⟩,rfl⟩) (i-j)
      (by rw [Int.cast_sub];linarith)
    obtain rfl := sub_eq_zero.mp same
    obtain rfl := mul_right_cancel₀ gp.ne' (add_right_cancel eq)
    rfl

theorem gate_off (safe : SafeAxis γ e z) (free : a ∉ badWidths γ e z) (mp : 4 ≤ m)
    (i : ↥(axial z) × ℤ) (j : ↥(axial z) × Bool) :
    gateLevel γ a m i ≠ faceLevel γ e j := by
  intro eq
  have zero := width_ok free mp i.1.property (t:=faceLevel γ e j) (.inr ⟨j,rfl⟩) i.2 eq
  exact safe.2 _ i.1.property j (by simpa only [gateLevel,zero,Int.cast_zero,zero_mul,add_zero] using eq)

#print axioms gateSystem
#print axioms gate_off
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
