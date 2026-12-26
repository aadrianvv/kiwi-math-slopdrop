import KiwiLean.R404.RingRoughWallSnapshot

/-! All walls of the domain and terminals enter a fixed finite list.
Only the domain levels will count towards the subdivision rank.
Using the list on both axes makes transposition exact. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
open Seam
def Known (f : Level) := ∃ x, Slope f x

def grade (f : Level) : ℝ := if h : Known f then h.choose else 0

theorem Known.grade_ok {f : Level} (h : Known f) : Slope f (grade f) := by
  rw [grade,dite_eq_left h]
  exact h.choose_spec

theorem Slope.grade_eq {f : Level} {x : ℝ} (h : Slope f x) : grade f = x :=
  tendsto_nhds_unique (Known.grade_ok ⟨x,h⟩) h

def margins (d : Tile) : Finset Level :=
  {fun n => (d n).xlo-1,fun n => (d n).xhi,fun n => (d n).ylo-1,fun n => (d n).yhi}

def catalog (A : Banks) : Finset Level := A.biUnion margins
def grades (A : Banks) := (catalog A).image grade
def marks (F : Finset Level) (n : ℕ) := Finset.univ.image fun f : F => f.val n

def Rated (d : Tile) := ∀ f ∈ margins d, Known f

def RatedSet (A : Banks) := ∀ d ∈ A, Rated d

variable {L : Lines} {d : Tile} {A : Banks}

theorem Aligned.rated (a : Aligned L d) : Rated d := by
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  exact ⟨(a.xl.sub 1).limit,a.xh.limit,(a.yl.sub 1).limit,a.yh.limit⟩

theorem AlignedSet.rated (a : AlignedSet L A) : RatedSet A := fun _ h => (a _ h).rated

theorem RatedSet.known (a : RatedSet A) (f : catalog A) : Slope f.val (grade f.val) := by
  obtain ⟨d,h,mem⟩ := Finset.mem_biUnion.mp f.property
  exact (a d h f.val mem).grade_ok

theorem RatedSet.insert (a : RatedSet A) (ad : Rated d) : RatedSet (insert d A) :=
  by rw [RatedSet,Finset.forall_mem_insert]; exact ⟨ad,a⟩

theorem margin_mem (h : d ∈ A) {f : Level} (mem : f ∈ margins d) (n : ℕ) :
    f n ∈ marks (catalog A) n := by
  have sub : f ∈ catalog A := Finset.mem_biUnion.mpr ⟨d,h,mem⟩
  exact Finset.mem_image.mpr ⟨⟨f,sub⟩,Finset.mem_univ _,rfl⟩

theorem fixed_margin (h : d ∈ A) (n : ℕ) :
    FixedBy (marks (catalog A) n) (marks (catalog A) n) (d n).sites := by
  apply rectangle_fixed
  · exact margin_mem h (f:=fun n => (d n).xlo-1) (by simp [margins]) n
  · exact margin_mem h (f:=fun n => (d n).xhi) (by simp [margins]) n
  · exact margin_mem h (f:=fun n => (d n).ylo-1) (by simp [margins]) n
  exact margin_mem h (f:=fun n => (d n).yhi) (by simp [margins]) n

theorem fixed_sites {B : Banks} (sub : B ⊆ A) (n : ℕ) :
    FixedBy (marks (catalog A) n) (marks (catalog A) n) (sites B n) := by
  intro u v x y
  exact ⟨fun ⟨d,h,m⟩ => ⟨d,h,(fixed_margin (sub h) n _ _ x y).mp m⟩,
    fun ⟨d,h,m⟩ => ⟨d,h,(fixed_margin (sub h) n _ _ x y).mpr m⟩⟩

#print axioms RatedSet.known
#print axioms fixed_sites
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
