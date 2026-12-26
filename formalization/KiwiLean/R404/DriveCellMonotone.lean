import KiwiLean.R404.DriveCellWhite
import KiwiLean.R404.DriveCellVisible

/-! Every mixed-sign panel becomes an increasing event on the product
of the one-color boundary relations. No conditions on the realizability
of the supplied relations are needed. -/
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

namespace White

variable {k : ℕ}

variable {G H : Records} {R S : ArrayData} {V : Set Site}

theorem promote (le : ∀ c, below (G c b) (H c b)) (h : route n G V b x y) :
    route n H V b x y := by
  obtain ⟨m,e,w⟩ := h
  induction w with
  | refl => exact route.refl m (le _ e)
  | tail _ edge ih =>
    obtain ⟨v,j,adj|⟨c,sub,t⟩⟩ := edge
    · exact ih.edge adj v (le _ j)
    exact ih.jump sub (le c t) v (le _ j)

theorem lift_crossing (le : ∀ c, below (G c b) (H c b)) :
    G ∈ crossing n D P Q b → H ∈ crossing n D P Q b := by
  rintro ⟨x,p,y,q,w⟩
  exact ⟨x,p,y,q,promote le w⟩

def expand (n : ℕ) (R : ArrayData) : Records := fun c => decode n (R c)

theorem lift_vote (le : ∀ c, below (R c) (S c)) (T : Query) :
    expand n R ∈ vote n T → expand n S ∈ vote n T := by
  simp only [vote]
  cases T.color
  · exact fun h g => h (lift_crossing (G:=expand n S) (H:=expand n R) (b:=false)
      (fun c => anti (le c)) g)
  exact lift_crossing (G:=expand n R) (H:=expand n S) (b:=true) le

def success (n : ℕ) (F : ι → Query) := expand n ⁻¹' panel n F

theorem increasing (le : ∀ c, below (R c) (S c)) (F : ι → Query) :
    R ∈ success n F → S ∈ success n F := by
  simp only [success,mem_preimage,panel,mem_iInter]
  exact fun h i => lift_vote le _ (h i)

theorem expand_measurable (n : ℕ) : Measurable (expand n) :=
  Measurable.of_eval fun c => (decode_measurable n).comp (measurable_pi_apply c)

theorem measurable [Fintype ι] (n : ℕ) (F : ι → Query) : MeasurableSet (success n F) :=
  (panel_measurable n F).preimage (expand_measurable n)

#print axioms increasing

end White

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
