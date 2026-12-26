import KiwiLean.R404.RingRoughRailStable

/-! For each fixed pair of rails and every fixed resolution the
active labels stabilize jointly. The deterministic condition involves
the entire finite set of forbidden transverse levels. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {A : Banks} {w : Seam.Window} {p q : Tile}

theorem radius_slope (m : ℕ) :
    Slope (fun n => (railRadius m n:ℤ)) (1/(m:ℝ)^9) := by
  simp only [Slope,railRadius,Int.cast_natCast]
  exact cellsAt_scaled meshRadius mesh_pos mesh_big (by positivity)

theorem width_slope (m : ℕ) :
    Slope (fun n => (railWidth m n:ℤ)) (1/(m:ℝ)) := by
  have h : Slope (fun n => (cellsAt (meshRadius n) (1/(m:ℝ)):ℤ)) (1/(m:ℝ)) := by
    simp only [Slope,Int.cast_natCast]
    exact cellsAt_scaled meshRadius mesh_pos mesh_big (by positivity)
  simpa only [railWidth,Nat.cast_add,Nat.cast_one] using h.add 1

namespace Plan
variable (D : Plan A w p q) {m : ℕ}
abbrev Label (m : ℕ) := Bool × Fin (D.labels m)

def pt (m n : ℕ) (j : D.Label m) : Site :=
  Seam.center (baseLine D.l n) (baseLine D.u n) (baseLine D.y n) (railRadius m n) j

def enable (m n : ℕ) (j : D.Label m) :=
  D.pt m n j ∈ slab A w n ∧ offLevels (borders A w p q n) (D.pt m n j).2 (railWidth m n)

def acrossAt (j : D.Label m) := if j.1 then D.l else D.u
def height (j : D.Label m) := D.y + j.2.val*(1/(m:ℝ)^9)

theorem xrate (j : D.Label m) : Slope (fun n => (D.pt m n j).1) (D.acrossAt j) := by
  unfold acrossAt
  rcases j with ⟨_|_,i⟩
  · exact Slope.floor D.u
  exact Slope.floor D.l

theorem yrate (j : D.Label m) : Slope (fun n => (D.pt m n j).2) (D.height j) := by
  have h := (Slope.floor D.y).plus ((radius_slope m).mul j.2.val)
  simpa only [pt,Seam.center,baseLine,height,Int.cast_natCast] using h

theorem avoids_x (j : D.Label m) {x : ℝ} (h : x ∈ grades (kit A w p q)) :
    D.acrossAt j ≠ x := by
  unfold acrossAt
  split
  · exact (D.clear x h).1
  exact (D.clear x h).2

theorem avoids_y (j : D.Label m) {x : ℝ} (h : x ∈ grades (kit A w p q)) :
    D.height j ≠ x := by
  have no := D.off x h ((j.2.val:ℚ)*(1/(m:ℚ)^9))
  push_cast at no
  exact no

theorem inside_locked (a : RatedSet (kit A w p q)) (j : D.Label m) :
    Locked (fun n => D.pt m n j ∈ slab A w n) := by
  have one (d : Tile) (mem : d ∈ kit A w p q) :=
    locked_membership (z:=fun n => D.pt m n j) a (D.xrate j) (D.yrate j)
      (fun _ h => ⟨D.avoids_x j h,D.avoids_y j h⟩) mem
  have any : Locked (fun n => ∃ d : A, D.pt m n j ∈ (d.val n).sites) :=
    Locked.some (fun d => one d.val (by simp [kit,d.property]))
  have box := one (drawn w) (by simp [kit])
  simpa only [slab,sites,mem_inter_iff,mem_ofPred_eq,Subtype.exists,exists_prop] using any.both box

theorem buffered (a : RatedSet (kit A w p q)) (j : D.Label m) :
    Locked (fun n => offLevels (borders A w p q n) (D.pt m n j).2 (railWidth m n)) := by
  let I := catalog (kit A w p q)
  have both (f : I) := D.off (grade f.val) (Finset.mem_image_of_mem grade f.property)
  have first (f : I) : grade f.val ≠ D.height j - 1/(m:ℝ) := by
    have no := both f ((j.2.val:ℚ)*(1/(m:ℚ)^9)-1/m)
    push_cast at no
    simpa [height,sub_eq_add_neg,add_assoc] using no.symm
  have last (f : I) : D.height j + 1/(m:ℝ) ≠ grade f.val := by
    have no := both f ((j.2.val:ℚ)*(1/(m:ℚ)^9)+1/m)
    push_cast at no
    simpa [height,add_assoc] using no
  have valid (f : I) := ((a.known f).less ((D.yrate j).minus (width_slope m)) (first f)).either
    (((D.yrate j).plus (width_slope m)).less (a.known f) (last f))
  simpa only [offLevels,borders,marks,I,Finset.forall_mem_image,Finset.mem_univ,true_implies]
    using Locked.every valid

theorem fixed_labels (a : RatedSet (kit A w p q)) (m : ℕ) :
    ∃ B : D.Label m → Prop, ∀ᶠ n in atTop, ∀ j, D.enable m n j ↔ B j := by
  choose B ok using fun j : D.Label m => (D.inside_locked a j).both (D.buffered a j)
  exact ⟨B,eventually_all.mpr ok⟩

#print axioms fixed_labels
end Plan
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
