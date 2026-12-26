import KiwiLean.R404.DriveCellApprox

/-! Local score approximation only needs to handle panels in general
position. It yields the full average criterion on all boards and with
arbitrary terminal coincidences. -/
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

def LocalApproximation :=
  ∀ {ι : Type} [Fintype ι] (F : ι → Query), Query.Free F → Approx F

theorem single (T : Query) (pay : Sparse (fun i => Exact.mass (T.vote i))) :
    Steady T.vote := by
  obtain ⟨D,P,Q,b,h⟩ := T
  have sm := h.slow b
  cases b
  · have eq (n) : 1-Exact.mass (event D P Q false n) = Exact.mass (Exact.link D P Q false n) := by
      change 1-Exact.mass (Exact.link D P Q false n)ᶜ = _
      rw [Exact.link,mass_compl (path_ms ..),sub_sub_cancel]
    change Sparse (fun i => Exact.mass (event D P Q false i)) at pay
    have read := pay.complement
    simp only [eq] at read
    obtain ⟨v,hv⟩ := read.limit sm
    exact (h.steady hv).neg
  obtain ⟨v,hv⟩ := pay.limit sm
  exact h.steady hv

theorem LocalApproximation.limit [Fintype ι] (pay : LocalApproximation) (free : Query.Free F) :
    ∃ v, Tendsto (fun n => Exact.mass (Query.panel F n)) atTop (𝓝 v) := by
  have good (i) : Steady (F i).vote := by
    let f : Unit → ι := fun _ => i
    have inj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
    apply single
    have eq : Query.panel (F ∘ f) = (F i).vote := by ext;simp [Query.panel,f]
    simpa only [eq] using (pay _ (free.restrict inj)).sparse
  exact (pay F free).sparse.limit (Query.panel_steady F good).slow

theorem LocalApproximation.average (pay : LocalApproximation) : AveragePrices := by
  apply Query.generic_iff.mp
  intro ι _ F free
  obtain ⟨v,lim⟩ := pay.limit free
  exact ⟨v,lim.cesaro.congr fun n => by rw [div_eq_inv_mul];rfl⟩

#print axioms LocalApproximation.average

end Contact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
