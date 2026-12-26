import KiwiLean.R404.DriveBlockSweep
import KiwiLean.R404.DriveReadTelescope

/-! Thin arrays of mesoscopic blocks have vanishing total refill
disagreement, even when the locations vary with the mesh and the
width diverges. -/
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


def SlowWidth (u : ℕ → ℕ) := ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, K*u n ≤ n

theorem array_mean (T : Query) {w : ℕ → ℕ} (min : ∀ n, 80 ≤ w n) (small : SlowWidth w)
    {U : ℕ → Set Site} (rows : ∀ n, ∃ F, Aligned F (w n) ∧ U n ⊆ patches F (w n)) :
    Mean (fun n => loss (T.vote n) (U n)) 0 := by
  refine telescope (g:=price T) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) ?_
  intro ε p
  have pos : 0 < ε/13 := by positivity
  obtain ⟨K,ok⟩ := vote_motion T pos
  refine ⟨K,?_⟩
  intro C cp
  obtain ⟨L,_,cost⟩ := inexpensive T pos cp
  filter_upwards [small L,eventually_ge_atTop K] with n big high r hr lo
  obtain ⟨F,h,s⟩ := rows n
  obtain ⟨i,hi,pay⟩ := cost _ (min n) n big _ lo F h _ s
  have m := (vote_search T n).answer
  rw [translate m (diagonal i) (U n)]
  apply (loss_compare m ((measurePreserving_shiftConfig critical _).measurable m) _).trans
  linarith only [pay,ok n high r hr i hi]

#print axioms array_mean

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
