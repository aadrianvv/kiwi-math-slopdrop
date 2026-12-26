import KiwiLean.R404.DriveReadInfluence

/-! Refilling an arbitrary finite set from a fresh field costs at
most the sum of the individual influences. No monotonicity needed. -/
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

abbrev pairs := (crit).prod (crit)
variable {B : Set Config} {U : Set Site} {F : Finset Site}

def alt (U : Set Site) (A : Set Config) :=
  (fun p : Config × Config => refresh U p.1 p.2) ⁻¹' A

def loss (A : Set Config) (U : Set Site) :=
  pairs.real (errors (alt ∅ A) (alt U A))

theorem error_meas (m : MeasurableSet A) (q : MeasurableSet B) : MeasurableSet (errors A B) :=
  (m.diff q).union (q.diff m)

theorem refill (x : Site) (U : Set Site) (ω ν : Config) :
    refresh (insert x U) ω ν = refresh U ω ν ∨
    refresh (insert x U) ω ν = turn x (refresh U ω ν) := by
  have off (i) (e : i ≠ x) : refresh (insert x U) ω ν i = refresh U ω ν i := by
    by_cases q : i ∈ U
    · rw [refresh_in (mem_insert_of_mem _ q),refresh_in q]
    rw [refresh_out (by simp [e,q]),refresh_out q]
  by_cases q : ν x = refresh U ω ν x
  · left
    funext i
    rcases eq_or_ne i x with rfl|e
    · rwa [refresh_in (mem_insert ..)]
    exact off i e
  right
  funext i
  rcases eq_or_ne i x with rfl|e
  · rw [refresh_in (mem_insert ..)]
    simp [turn]
    revert q
    cases ν i <;> cases refresh U ω ν i <;> decide
  simp [turn,e,off i e]

theorem loss_bound (m : MeasurableSet A) (F : Finset Site) :
    loss A F ≤ ∑ x ∈ F, influence A x := by
  induction F using Finset.induction_on with
  | empty => simp [loss,errors]
  | @insert x F no ih =>
    rw [Finset.sum_insert no,Finset.coe_insert]
    have sub : errors (alt ∅ A) (alt (insert x (F : Set Site)) A) ⊆
        alt F (errors A (turn x ⁻¹' A)) ∪ errors (alt ∅ A) (alt F A) := by
      intro p
      simp only [errors,Set.mem_union,Set.mem_sdiff,alt,mem_preimage]
      rcases refill x F p.1 p.2 with eq|eq <;> rw [eq] <;> tauto
    have ms := error_meas m ((preserves x).measurable m)
    have h : pairs.real (alt F (errors A (turn x ⁻¹' A))) = influence A x :=
      (refresh_preserves F).measureReal_preimage ms.nullMeasurableSet
    exact (measureReal_mono sub).trans
      ((measureReal_union_le ..).trans (add_le_add h.le ih))

#print axioms loss_bound

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
