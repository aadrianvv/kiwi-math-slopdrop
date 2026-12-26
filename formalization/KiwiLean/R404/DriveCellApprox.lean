import KiwiLean.R404.DriveCellScore
import KiwiLean.R404.DriveCellRefine
import KiwiLean.R404.DriveCellSparse

/-! Local score approximation for a full panel. The subdivision
and score can depend on the target accuracy. Bound the mean absolute
error of the decisions evaluated in the same graph. -/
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

open Rhombus Rhombus.ArcRead
variable {k : ℕ} {a d : ℤ}

namespace Contact

variable {F : ι → Query}

def Approx (F : ι → Query) :=
  ∀ ε : ℝ, 0 < ε → ∃ d k : ℕ, ∃ dp : 0 < d, 0 < k ∧ ∃ S : Score k, ∀ᶠ n in atTop,
    let m := odd (k*n)
    let A := panel m (Mosaic.dilate dp ∘ F)
    (∫ G, |A.indicator (fun _ => (1:ℝ)) G - S.value n G| ∂product m) ≤ ε

theorem Approx.sparse [Fintype ι] (pay : Approx F) :
    Sparse (fun i => Exact.mass (Query.panel F i)) := by
  intro ε ep
  obtain ⟨d,k,dp,kp,S,good⟩ := pay _ ep
  obtain ⟨v,hv⟩ := S.limit
  refine ⟨d,k,_,_,dp,kp,hv,?_⟩
  filter_upwards [good] with n h
  let m := odd (k*n)
  have p : 0 < m := by unfold m odd;omega
  let J := Mosaic.dilate dp ∘ F
  let I := (panel m J).indicator (fun _ => (1:ℝ))
  have ok : Integrable I (product m) := (integrable_const _).indicator (panel_measurable m J)
  have eq : Exact.mass (Query.panel F (d*m)) = ∫ G, I G ∂product m := by
    unfold I J
    rw [← dilate_panel dp,← Mosaic.price p,integral_indicator (panel_measurable _ _),
      setIntegral_const,smul_eq_mul,mul_one]
  change |Exact.mass (Query.panel F (d*m)) - ∫ G, S.value n G ∂product m| ≤ ε
  rw [eq,← integral_sub ok (S.integrable n),← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using h)

#print axioms Approx.sparse

end Contact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
