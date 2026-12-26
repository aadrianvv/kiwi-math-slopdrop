import KiwiLean.R404.DriveArcRun
import KiwiLean.R404.DrivePanelPrices

/-! A prescribed west segment, with either end allowed to move
inward. Its site set is exactly the contact set of the selected
exterior arc at every positive integer dilation. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

def side (k : ℕ) (a b : ℤ) : Rect := ⟨-(k:ℤ),-(k:ℤ),a,b⟩

structure Wide (δ : ℝ) (k : ℕ) (a b : ℤ) : Prop where
  kp : 0 < k
  left : -(k:ℤ) ≤ a
  order : a < b
  right : b ≤ k
  low : (a:ℝ)+k < δ*k
  high : (k:ℝ)-b < δ*k

def lo (k : ℕ) (a : ℤ) (n : ℕ) := ⌊((a:ℝ)/k)*n⌋+1-rise true
def hi (k : ℕ) (b : ℤ) (n : ℕ) := ⌊((b:ℝ)/k)*n⌋-rise true

def source (k : ℕ) (a b : ℤ) := col (lo k a) (hi k b)

variable {δ : ℝ} (s : Wide δ k a b)
include s

theorem Wide.active : Exact.Active (side k a b) := ⟨le_rfl,s.order.le⟩

theorem Wide.segment : Exact.Segment (side k a b) := by
  have := s.order
  simp [Exact.Segment,side,this]

theorem Wide.inside : (side k a b).inside (board k) :=
  ⟨le_rfl,by change -(k:ℤ) ≤ k;omega,s.left,s.right⟩

theorem Wide.sep (h : InteriorPort k P) : Disjoint P.sites (side k a b).sites := by
  have := s.kp
  apply disjoint_left.mpr
  intro x hx hy
  exact (h.xl.trans_le hx.1).not_ge hy.2.1

theorem Wide.height : Height true (lo k a) (hi k b) := by
  have kp := s.kp
  refine ⟨((a:ℝ)/k)*2,((b:ℝ)/k)*2,?_,?_⟩
  · apply ((floor_limit ((a:ℝ)/k)).mul_const 2).congr'
    filter_upwards [eventually_gt_atTop 0] with n pos
    simp only [lo,lengthScale]
    push_cast
    field_simp
    ring
  apply ((floor_limit ((b:ℝ)/k)).mul_const 2).congr'
  filter_upwards [eventually_gt_atTop 0] with n pos
  simp only [hi,lengthScale]
  push_cast
  field_simp
  ring

theorem Wide.near : Near true δ (lo k a) (hi k b) := by
  have kp : (0:ℝ) < k := by exact_mod_cast s.kp
  have left : -1 ≤ (a:ℝ)/k := (le_div_iff₀ kp).mpr (by
    simpa only [neg_one_mul] using (show -(k:ℝ) ≤ a by exact_mod_cast s.left))
  have right : (b:ℝ)/k ≤ 1 := (div_le_iff₀ kp).mpr (by simpa using
    (show (b:ℝ) ≤ k by exact_mod_cast s.right))
  have lt : (a:ℝ)/k < (b:ℝ)/k := by gcongr;exact s.order
  have bound := (floor_limit ((a:ℝ)/k)).eventually_lt_const
    ((div_lt_iff₀ kp).mpr (show (a:ℝ) < (δ-1)*k by linarith only [s.low]))
  have bound' := (floor_limit ((b:ℝ)/k)).eventually_const_lt
    ((lt_div_iff₀ kp).mpr (show (1-δ)*k < (b:ℝ) by linarith only [s.high]))
  filter_upwards [eventually_gt_atTop 0,bound,bound',
    (floor_limit ((a:ℝ)/k)).eventually_lt (floor_limit ((b:ℝ)/k)) lt] with n pos x y z
  have np : (0:ℝ) < n := by exact_mod_cast pos
  have low : -(n:ℤ) ≤ ⌊((a:ℝ)/k)*n⌋ := Int.le_floor.mpr (by
    simpa using mul_le_mul_of_nonneg_right left np.le)
  have high : ⌊((b:ℝ)/k)*n⌋ ≤ (n:ℤ) := by
    have bound : ((b:ℝ)/k)*n ≤ (n:ℝ) := by simpa using mul_le_mul_of_nonneg_right right np.le
    exact_mod_cast (Int.floor_le _).trans bound
  have ord : ⌊((a:ℝ)/k)*n⌋ < ⌊((b:ℝ)/k)*n⌋ := by
    exact_mod_cast (div_lt_div_iff_of_pos_right np).mp z
  refine ⟨⟨by unfold lo;omega,by unfold hi;omega,by unfold lo hi;omega⟩,?_,?_⟩
  · have l : -(n:ℝ) ≤ ⌊((a:ℝ)/k)*n⌋ := by exact_mod_cast low
    unfold lo
    push_cast
    rw [abs_le]
    constructor <;> linarith only [l,(div_lt_iff₀ np).mp x]
  have r : (⌊((b:ℝ)/k)*n⌋:ℝ) ≤ n := by exact_mod_cast high
  unfold hi
  push_cast
  rw [abs_le]
  constructor <;> linarith only [r,(lt_div_iff₀ np).mp y]

theorem Wide.scaled (n : ℕ) :
    Square.shore true (k*n) (lo k a (k*n)) (hi k b (k*n)) = (stretch (side k a b) n).sites := by
  have kp : (k:ℝ) ≠ 0 := by exact_mod_cast s.kp.ne'
  have one (u : ℤ) : ⌊((u:ℝ)/k)*((k*n:ℕ):ℝ)⌋ = u*n := by
    rw [show (u:ℝ)/k*((k*n:ℕ):ℝ) = ((u*(n:ℤ):ℤ):ℝ) by push_cast;field_simp,Int.floor_intCast]
  ext x
  simp only [Square.shore,Set.mem_ofPred_eq,lo,hi,one,innerX,ite_true,stretch,side,Rect.sites]
  simp only [Nat.cast_mul,neg_mul]
  omega

#print axioms Wide.near
#print axioms Wide.scaled

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
