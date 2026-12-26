import KiwiLean.R404.DriveBlockToggle

/-! Antisymmetry of the local circuit score under reversal of
the block. Exterior changes leave the score untouched. -/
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


theorem odd (z : Site) (t : ℕ) (ω : Config) :
    signal z t (invert (boxAround z t) ω) = -signal z t ω := by
  have one : invert (boxAround z t) ω ∈ white z t ↔ ω ∈ black z t :=
    white_local (ν:=flipColors ω) fun _ q => by simp [invert,q,flipColors]
  have two : invert (boxAround z t) ω ∈ black z t ↔ ω ∈ white z t :=
    white_local (ω:=flipColors (invert (boxAround z t) ω)) fun _ q => by
      simp [invert,q,flipColors]
  simp only [signal,yes,indicator_apply,one,two,neg_sub]

theorem same (off : Disjoint (boxAround z t) U) (ω : Config) :
    signal z t (invert U ω) = signal z t ω := by
  have e : EqOn (invert U ω) ω (boxAround z t) := fun _ q => by
    simp [invert,disjoint_left.mp off q]
  simp only [signal,yes,indicator_apply,white_local e,black_local e]

theorem vanish (fin : U.Finite) {f : Config → ℝ} (m : Measurable f)
    (anti : ∀ ω, f (invert U ω) = -f ω) : ∫ ω, f ω ∂crit = 0 := by
  have eq := integral_map (μ:=crit) (preserves fin).measurable.aemeasurable
    (f:=f) m.aestronglyMeasurable
  rw [(preserves fin).map_eq] at eq
  simp only [anti,integral_neg] at eq
  linarith

theorem pair_mean (m : MeasurableSet A) (q : MeasurableSet B) :
    (∫ ω, yes B ω * yes A ω ∂crit) = Exact.mass (A ∩ B) := by
  have eq (ω) : yes B ω * yes A ω = yes (A ∩ B) ω := by
    by_cases a : ω ∈ A <;> by_cases b : ω ∈ B <;> simp [yes,a,b]
  simp only [eq]
  unfold yes
  rw [integral_indicator (m.inter q),setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem covariance (m : MeasurableSet A) (z : Site) (t : ℕ) :
    (∫ ω, signal z t ω * yes A ω ∂crit) =
      Exact.mass (A ∩ white z t) - Exact.mass (A ∩ black z t) := by
  simp only [signal,sub_mul]
  have one := white_measured z t
  have two := black_measured z t
  rw [integral_sub ((bounded_yes one).mul (bounded_yes m)).integrable
      ((bounded_yes two).mul (bounded_yes m)).integrable,
    pair_mean m one,pair_mean m two]

#print axioms covariance

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
