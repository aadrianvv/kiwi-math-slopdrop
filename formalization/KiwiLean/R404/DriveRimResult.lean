import KiwiLean.R404.DriveArcManyPrices
import KiwiLean.R404.DriveRimTransfer

/-! Convergence of segment panels even when the second side of the
crossing lies on any wall. Every query uses one color convention,
a common western endpoint, and an arbitrary common observer. -/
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

open KiwiLean.R404.GPSRoom.Signals
namespace Margin
variable {K : ℕ} {D Q : Rect} {c : Bool} {x : Site}

def family (k : ℕ) (b : ℤ) (x : Site) (c : Bool) : Set Query :=
  {T | ∃ a : ℤ, Wide 2 k a b ∧ T.D = board k ∧ T.Q = side k a b ∧
     T.color = c ∧ x ∈ T.P.sites}

theorem board_scale (k K : ℕ) : stretch (board k) K = board (k*K) := by
  simp [board,stretch]

theorem side_scale (k K : ℕ) (a b : ℤ) :
    stretch (side k a b) K = side (k*K) (a*K) (b*K) := by
  simp [side,stretch]

theorem span_scale (h : Wide 2 k a b) (kp : 0 < K) : Wide 2 (k*K) (a*K) (b*K) := by
  have p : 0 < (K:ℤ) := by exact_mod_cast kp
  refine admissible (Nat.mul_pos h.kp kp) ?_ (mul_lt_mul_of_pos_right h.order p) ?_
  · rw [Nat.cast_mul,← neg_mul]
    exact mul_le_mul_of_nonneg_right h.left p.le
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h.right p.le

theorem support (k : ℕ) (b : ℤ) (x : Site) (c : Bool) :
    Supported (family k b x c) := by
  intro K sm F sub
  apply (chain_prices (k*K) (b*K) (relocate (board k) K x) c).2 F
  intro E m
  obtain ⟨T,⟨a,span,d,q,col,mark⟩,rfl⟩ := sub E m
  have geo := T.geometry
  rw [d,q] at geo
  have sg := move_segment geo.src (board k) (j:=1) sm
  have pin := move_inside geo.src geo.first geo.size (j:=1) sm one_pos
  rw [board_scale] at pin
  refine ⟨a*K,Exact.move (board k) T.P K 1,span_scale span (by omega),
    ⟨sg.active,pin.1,pin.2.1,pin.2.2.1,pin.2.2.2⟩,sg,move_keep mark sm _,?_⟩
  simp only [inset,Query.vote,d,q,col,board_scale,side_scale]

def tests (k : ℕ) (b : ℤ) (x : Site) (c : Bool) := Query.vote '' family k b x c

theorem prices (k : ℕ) (b : ℤ) (x : Site) (c : Bool) :
    tests k b x c ⊆ segments ∧ PositivePrices (tests k b x c) :=
  ⟨by rintro _ ⟨T,_,rfl⟩;exact T.member,(support k b x c).prices⟩

theorem average (F : Finset Signal) (sub : ∀ E ∈ F, E ∈ tests k b x c) :
    (∀ E ∈ F, E ∈ segments) ∧ ∃ L, Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, (siteLaw critical).real (common F j)) / n)
        atTop (𝓝 L) := by
  obtain ⟨real,ok⟩ := prices k b x c
  obtain ⟨L,lim⟩ := ok F sub
  exact ⟨fun E m => real (sub E m),L,lim.cesaro.congr fun n => by rw [div_eq_inv_mul]⟩

#print axioms prices
#print axioms average

end Margin

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
