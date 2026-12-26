import KiwiLean.R404.DriveBlockResult
import KiwiLean.R404.DriveReadCouple

/-! Every mixed signed panel is asymptotically unchanged in
arithmetic mean under arbitrary couplings of the critical field
off finitely many moving, sublinear-width lattice strips. -/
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

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


variable {κ : Type} [Fintype κ] [Fintype ι]
variable {w : κ → ℕ → ℕ} {L : κ → ℕ → Set Site}

theorem panel (J : ι → Query) (tiny : ∀ i, SlowWidth (w i))
    (along : ∀ i n, ∃ b a, Strip b a (w i n) (L i n)) :
    Mean (fun n => loss (Query.panel J n) (⋃ i, L i n)) 0 := by
  refine finite_mean (fun i n => loss ((J i).vote n) (⋃ j, L j n))
    ?_ (fun _ => measureReal_nonneg) (fun n => panel_le J n _)
  intro i
  exact finite_mean (fun j n => loss ((J i).vote n) (L j n))
    (fun j => strip _ (tiny j) (along j)) (fun _ => measureReal_nonneg)
    (fun n => union_le (vote_search (J i) n).answer _)

theorem agree (J : ι → Query) (tiny : ∀ i, SlowWidth (w i))
    (along : ∀ i n, ∃ b a, Strip b a (w i n) (L i n))
    {μ : ℕ → Measure (Config × Config)} [∀ n, IsProbabilityMeasure (μ n)]
    (same : ∀ n, Coupled (⋃ i, L i n) (μ n)) :
    Mean (fun n => (μ n).real (different (Query.panel J n))) 0 := by
  refine finite_mean (fun _ : Bool => fun n => loss (Query.panel J n) (⋃ i, L i n))
    (fun _ => panel J tiny along) (fun _ => measureReal_nonneg) ?_
  intro n
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  exact (same n).bound (Query.panel_ms J n)

#print axioms agree

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
