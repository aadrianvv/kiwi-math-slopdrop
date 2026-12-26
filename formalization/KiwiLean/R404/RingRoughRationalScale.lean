import KiwiLean.R404.RingRoughLiteralSnapshot
import Mathlib.Tactic.DeriveCountable

/-! Converging integer edges define a real physical rectangle.
Strict containment of physical rectangles implies simultaneous
lattice containment for every sufficiently fine mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
structure Limit (d : Tile) (w : Seam.Window) : Prop where
  xl : Slope (fun n => (d n).xlo) w.l
  xh : Slope (fun n => (d n).xhi) w.r
  yl : Slope (fun n => (d n).ylo) w.b
  yh : Slope (fun n => (d n).yhi) w.t

def Strict (a b : Seam.Window) := b.l < a.l ∧ a.r < b.r ∧ b.b < a.b ∧ a.t < b.t
def Positive (w : Seam.Window) := w.l < w.r ∧ w.b < w.t

variable {d p : Tile} {w v : Seam.Window} {f g : Level} {x y : ℝ}

theorem Rated.physical (h : Rated d) : ∃ w, Limit d w := by
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at h
  obtain ⟨⟨l,a⟩,⟨r,b⟩,⟨u,c⟩,⟨t,e⟩⟩ := h
  refine ⟨⟨l,r,u,t⟩,?_,b,?_,e⟩
  · simpa only [sub_add_cancel] using a.add 1
  simpa only [sub_add_cancel] using c.add 1

theorem Spaced.lt (h : Spaced f g) (a : Slope f x) (b : Slope g y) : x < y := by
  obtain ⟨c,cp,ok⟩ := h
  have sm : c ≤ y-x := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (b.minus a) ?_
    filter_upwards [ok] with n big
    simpa only [Int.cast_sub] using (le_div_iff₀ (mesh_pos n)).mpr big
  linarith

theorem Limit.positive (h : Limit d w) (a : Wide d) : Positive w :=
  ⟨a.1.lt h.xl h.xh,a.2.lt h.yl h.yh⟩

theorem Limit.inside (a : Limit p v) (b : Limit d w) (sub : Strict v w) :
    ∀ᶠ n in atTop, (p n).sites ⊆ (d n).sites := by
  obtain ⟨l,r,s,t⟩ := sub
  filter_upwards [b.xl.order a.xl l,a.xh.order b.xh r,b.yl.order a.yl s,a.yh.order b.yh t]
    with n x y u v z hz
  exact ⟨x.trans hz.1,hz.2.1.trans y,u.trans hz.2.2.1,hz.2.2.2.trans v⟩

theorem drawn_limit (w : Seam.Window) : Limit (drawn w) w :=
  ⟨Slope.floor _,Slope.floor _,Slope.floor _,Slope.floor _⟩

structure RationalWindow where
  l : ℚ
  r : ℚ
  b : ℚ
  t : ℚ
  deriving Countable

def RationalWindow.real (a : RationalWindow) : Seam.Window := ⟨a.l,a.r,a.b,a.t⟩
def RationalWindow.tile (a : RationalWindow) := drawn a.real

theorem RationalWindow.rate (a : RationalWindow) : Limit a.tile a.real := drawn_limit _

#print axioms Limit.positive
#print axioms Limit.inside
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
