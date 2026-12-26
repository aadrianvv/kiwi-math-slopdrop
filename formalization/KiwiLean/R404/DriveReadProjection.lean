import KiwiLean.R404.DriveReadBasic

/-! Discarding unread fair signs does not change their correlation
with the answer, or with any revealed statistic. Distinct signs
remain orthogonal even after this adaptive selection. -/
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

namespace Search
variable (h : Search A W)
include h

theorem project {f : Config → ℝ} (m : Bounded f)
    (same : ∀ ω, ω ∉ W x → f (turn x ω) = f ω) :
    (∫ ω, sign x ω * f ω ∂crit) = ∫ ω, read W x ω * f ω ∂crit := by
  have one := (bounded_sign x).mul m
  have two := (h.bound x).mul m
  rw [← sub_eq_zero,← integral_sub one.integrable two.integrable]
  apply cancel (x:=x) (one.measured.sub two.measured)
  intro ω
  by_cases q : ω ∈ W x
  · simp [read,q,(h.fixed _ _).mpr q]
  have no := mt (h.fixed _ _).mp q
  simp [read,q,no,same ω q,sign_turn]

theorem off (e : x ≠ y) :
    ∫ ω, read W x ω * read W y ω ∂crit = 0 := by
  have stable (ω) (no : ω ∉ W x) : read W y (turn x ω) = read W y ω := by
    by_cases q : ω ∈ W y
    · simp [read,q,((h.stable x ω no).2 y).mpr q,sign_same e.symm]
    simp [read,q,mt ((h.stable x ω no).2 y).mp q]
  rw [← h.project (h.bound y) stable]
  apply cancel (x:=y) ((bounded_sign x).mul (h.bound y)).measured
  intro ω
  by_cases q : ω ∈ W y
  · simp [read,q,(h.fixed _ _).mpr q,sign_same e,sign_turn]
  simp [read,q,mt (h.fixed _ _).mp q]

theorem diagonal (x : Site) :
    (∫ ω, read W x ω * read W x ω ∂crit) = (crit).real (W x) := by
  have eq (ω) : read W x ω * read W x ω = yes (W x) ω := by
    by_cases q : ω ∈ W x
    · cases e : ω x <;> simp [read,yes,q,sign,e]
    simp [read,yes,q]
  simp only [eq,yes]
  rw [integral_indicator (h.seen x),setIntegral_const,smul_eq_mul,mul_one]

theorem answer_projection (x : Site) :
    (∫ ω, sign x ω * yes A ω ∂crit) = ∫ ω, read W x ω * yes A ω ∂crit := by
  refine h.project (bounded_yes h.answer) ?_
  intro ω no
  simp only [yes,indicator_apply,(h.stable x ω no).1]

#print axioms off
#print axioms answer_projection

end Search

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
