import KiwiLean.R404.DriveReadSign

/-! Bounded sign statistics of a search, together with the
minimal stability properties for its unrevealed sites. -/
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

structure Bounded (f : Config → ℝ) : Prop where
  measured : Measurable f
  small : ∀ ω, |f ω| ≤ 1

variable {f g : Config → ℝ}

theorem Bounded.integrable (h : Bounded f) : Integrable f crit :=
  (integrable_const (1:ℝ)).mono' h.measured.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs];exact h.small ω)

theorem Bounded.mul (h : Bounded f) (j : Bounded g) : Bounded (fun ω => f ω * g ω) :=
  ⟨h.measured.mul j.measured,fun ω => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.small _)).trans (j.small _)⟩

theorem Bounded.mask (h : Bounded f) (m : MeasurableSet A) : Bounded (A.indicator f) :=
  ⟨h.measured.indicator m,fun ω => by
    by_cases p : ω ∈ A
    · rw [indicator_of_mem p]
      exact h.small _
    simp [p]⟩

theorem bounded_sign (x : Site) : Bounded (sign x) :=
  ⟨sign_measurable _,fun ω => (sign_abs x ω).le⟩

def yes (A : Set Config) := A.indicator (fun _ => (1:ℝ))

theorem bounded_yes (m : MeasurableSet A) : Bounded (yes A) :=
  Bounded.mask ⟨measurable_const,fun _ => by simp⟩ m

structure Search (A : Set Config) (W : Site → Set Config) : Prop where
  answer : MeasurableSet A
  seen : ∀ x, MeasurableSet (W x)
  fixed : ∀ x ω, turn x ω ∈ W x ↔ ω ∈ W x
  stable : ∀ x ω, ω ∉ W x → (turn x ω ∈ A ↔ ω ∈ A) ∧
    ∀ y, turn x ω ∈ W y ↔ ω ∈ W y

def read (W : Site → Set Config) (x : Site) := (W x).indicator (sign x)

theorem Search.bound (h : Search A W) (x : Site) : Bounded (read W x) :=
  (bounded_sign x).mask (h.seen x)

#print axioms Search.bound

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
