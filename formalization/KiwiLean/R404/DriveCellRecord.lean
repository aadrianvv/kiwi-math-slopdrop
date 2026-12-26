import KiwiLean.R404.DriveCellTrace
import KiwiLean.R404.DriveCellInput

/-! Moving between independent copies of one boundary trace and
paths in the assembled coloring. The trace value at the diagonal
recovers a boundary site's bit exactly. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {G : Records} {a : Sheets}

def sample (n : ℕ) (a : Sheets) := assemble (index n) (base n) a
def tables (n : ℕ) (a : Sheets) : Records := fun c => record n (a c)

theorem read_bit (mem : x ∈ tile n c) :
    sample n a x = a c (-base n c + x) := by
  simp only [sample,assemble,select,shiftConfig,locate mem]

theorem local_iff :
    -base n c + x ∈ square n ∩ bit (a c) b ↔ x ∈ tile n c ∩ bit (sample n a) b := by
  rw [mem_inter_iff,mem_inter_iff,square_iff]
  exact and_congr_right fun m => by simp only [bit,mem_ofPred_eq,read_bit m]

theorem route_iff :
    through n (tables n a) c b x y ↔
      x ∈ rim n ∧ y ∈ rim n ∧ Walk (tile n c ∩ bit (sample n a) b) x y := by
  simp only [through,tables,record,decide_eq_true_eq,rim_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro w
    have h := w.add_left (base n c) (V:=tile n c ∩ bit (sample n a) b)
      (fun z hz => local_iff.mp (by rwa [neg_add_cancel_left]))
    rwa [add_neg_cancel_left,add_neg_cancel_left] at h
  exact fun w => w.add_left (-base n c) fun _ m => local_iff.mpr m

def entry (n : ℕ) (G : Records) (b : Bool) (x : Site) :=
  through n G (index n x) b x x

theorem entry_iff (p : 0 < n) :
    entry n (tables n a) b x ↔ x ∈ rim n ∧ x ∈ bit (sample n a) b := by
  rw [entry,route_iff]
  exact ⟨fun h => ⟨h.1,h.2.2.1.2⟩,fun h => ⟨h.1,h.1,Walk.refl ⟨covers p x,h.2⟩⟩⟩

#print axioms route_iff
#print axioms entry_iff

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
