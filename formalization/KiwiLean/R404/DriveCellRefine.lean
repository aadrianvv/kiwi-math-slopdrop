import KiwiLean.R404.DriveCellPrice

/-! Refine the unit cells by an arbitrary integer factor. Every
subdivision gives the same price as one graph with a proportionally
larger boundary relation at each original address. -/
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

variable {m : ℕ}

theorem segment (s : Exact.Segment P) (mp : 0 < m) : Exact.Segment (stretch P m) := by
  have p : 0 < (m:ℤ) := by exact_mod_cast mp
  rcases s with ⟨eq,h⟩|⟨eq,h⟩
  · exact Or.inl ⟨congrArg (· * (m:ℤ)) eq,mul_lt_mul_of_pos_right h p⟩
  exact Or.inr ⟨congrArg (· * (m:ℤ)) eq,mul_lt_mul_of_pos_right h p⟩

def dilate (p : 0 < m) (T : Query) : Query :=
  ⟨stretch T.D m,stretch T.P m,stretch T.Q m,T.color,T.geometry.size.stretch p,
    scale_inside T.geometry.first _,scale_inside T.geometry.last _,segment T.geometry.src p,
    segment T.geometry.dst p,stretch_apart T.geometry.off p⟩

theorem dilate_vote (p : 0 < m) (T : Query) :
    (dilate p T).vote n = T.vote (m*n) := by
  cases h : T.color <;> simp only [Query.vote,dilate,event,h,signed,openPath,Bool.false_eq_true,
    ite_true,ite_false,Exact.twice]

theorem dilate_panel (p : 0 < m) (F : ι → Query) :
    Query.panel (dilate p ∘ F) n = Query.panel F (m*n) := by
  ext ω
  simp only [Query.panel,Function.comp_apply,mem_ofPred_eq,dilate_vote]

theorem refine_price [Fintype ι] (mp : 0 < m) (np : 0 < n) (F : ι → Query) :
    (product n).real (panel n (dilate mp ∘ F)) = (product (m*n)).real (panel (m*n) F) := by
  rw [price np,price (Nat.mul_pos mp np),dilate_panel]

#print axioms refine_price

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
