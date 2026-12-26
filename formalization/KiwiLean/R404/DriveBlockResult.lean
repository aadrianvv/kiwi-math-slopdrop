import KiwiLean.R404.DriveBlockMean
import KiwiLean.R404.DriveBlockCovering
import KiwiLean.R404.DriveReadPanel

/-! Repainting an arbitrary portion of a moving strip of sublinear
width changes a signed crossing vote with probability tending to zero
in arithmetic mean. This applies even to strips along a terminal. -/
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


theorem clip_loss (T : Query) (n : ℕ) (U : Set Site) :
    loss (T.vote n) U = loss (T.vote n) (trim T.D n U) := by
  have eq : alt U (T.vote n) = alt (trim T.D n U) (T.vote n) := by
    ext p
    simp only [alt,mem_preimage]
    apply Query.vote_local
    intro x m
    by_cases q : x ∈ U
    · rw [refresh_in q,refresh_in (show x ∈ (trim T.D n U : Set Site) from trimmed.mpr ⟨m,q⟩)]
    rw [refresh_out q,refresh_out (show x ∉ (trim T.D n U : Set Site) from
      fun t => q (trimmed.mp t).2)]
  unfold loss
  rw [eq]

theorem strip (T : Query) {w : ℕ → ℕ} (tiny : SlowWidth w)
    {U : ℕ → Set Site} (along : ∀ n, ∃ b a, Strip b a (w n) (U n)) :
    Mean (fun n => loss (T.vote n) (U n)) 0 := by
  choose b a fit using along
  let V := fun n => (trim T.D n (U n) : Set Site)
  let d := fun n => max (w n) 20
  have high (n) : 80 ≤ 4*d n := by unfold d;omega
  have slow : SlowWidth (fun n => 4*d n) := by
    intro K
    filter_upwards [tiny (K*4),eventually_ge_atTop (K*4*20)] with n sm big
    rw [← mul_assoc]
    unfold d
    rcases le_total (w n) 20 with l|l
    · simpa only [max_eq_right l] using big
    simpa only [max_eq_left l] using sm
  let L := fun i n => split (b n) (d n) (V n) i
  refine finite_mean (fun i n => loss (T.vote n) (L i n)) ?_ (fun _ => measureReal_nonneg) ?_
  · intro i
    refine array_mean T high slow ?_
    intro n
    have m : Strip (b n) (a n) (d n) (V n) := by
      intro x q
      have u := fit n x (trimmed.mp q).2
      unfold near at u ⊢
      unfold d
      omega
    exact split_array (by unfold d;omega) m (Finset.finite_toSet _) i
  intro n
  rw [clip_loss T n (U n)]
  have h := union_le (vote_search T n).answer (split (b n) (d n) (V n))
  rw [split_union] at h
  exact h

#print axioms strip

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
