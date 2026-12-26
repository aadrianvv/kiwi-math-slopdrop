import KiwiLean.R404.DriveReadCouple
import KiwiLean.R404.DriveReadSeam

/-! Uniform vanishing of the disagreement cost in arithmetic mean
for all couplings agreeing away from finitely many moving seams.
This includes simultaneous correlated changes of the seam colors. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

theorem together [Fintype ι] {κ : Type} [Fintype κ] (J : ι → Query)
    {L : κ → ℕ → Set Site} (thin : ∀ i n, Thin (L i n))
    {μ : ℕ → Measure (Config × Config)} [∀ n, IsProbabilityMeasure (μ n)]
    (same : ∀ n, Coupled (⋃ i, L i n) (μ n)) :
    Mean (fun n => (μ n).real (different (Query.panel J n))) 0 := by
  refine finite_mean (fun _ : Bool => fun n => loss (Query.panel J n) (⋃ i, L i n))
    (fun _ => seams J thin) (fun _ => measureReal_nonneg) ?_
  intro n
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  exact (same n).bound (Query.panel_ms J n)

#print axioms together

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
