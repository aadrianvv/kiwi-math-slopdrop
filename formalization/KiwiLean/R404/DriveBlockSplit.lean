import KiwiLean.R404.DriveBlockMix
import KiwiLean.R404.DriveBlockTogether
import KiwiLean.R404.DriveBlockSubset

/-! A panel becomes asymptotically independent of any event supported
on a region overlapping the panel boards along moving thin strips.
The second observation may vary arbitrarily with the mesh. -/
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


theorem restrict_loss (h : SiteLocal U A) (V : Set Site) :
    loss A V = loss A (U ∩ V) := by
  have eq : alt V A = alt (U ∩ V) A := by
    ext p
    simp only [alt,mem_preimage]
    apply h
    intro x m
    by_cases q : x ∈ V
    · rw [refresh_in q,refresh_in (show x ∈ U ∩ V from ⟨m,q⟩)]
    rw [refresh_out q,refresh_out (show x ∉ U ∩ V from fun t => q t.2)]
  unfold loss
  rw [eq]

def boards (J : ι → Query) (n : ℕ) := ⋃ i, (stretch (J i).D n).sites

theorem local_panel (J : ι → Query) (n : ℕ) : SiteLocal (boards J n) (Query.panel J n) := by
  intro ω ν h
  simp only [Query.panel,mem_ofPred_eq]
  exact forall_congr' fun i => Query.vote_local (J i) fun x m => h x (mem_iUnion.mpr ⟨i,m⟩)

theorem split_mean [Fintype ι] {κ : Type} [Fintype κ] (J : ι → Query)
    {w : κ → ℕ → ℕ} {L : κ → ℕ → Set Site} (tiny : ∀ i, SlowWidth (w i))
    (along : ∀ i n, ∃ b a, Strip b a (w i n) (L i n))
    {B : ℕ → Set Config} (m : ∀ n, MeasurableSet (B n)) {V : ℕ → Set Site}
    (loc : ∀ n, SiteLocal (V n) (B n)) (off : ∀ n, boards J n ∩ V n ⊆ ⋃ i, L i n) :
    Mean (fun n => |Exact.mass (Query.panel J n ∩ B n) -
      Exact.mass (Query.panel J n)*Exact.mass (B n)|) 0 := by
  refine finite_mean (fun _ : Bool => fun n => loss (Query.panel J n) (⋃ i, L i n))
    (fun _ => panel J tiny along) (fun _ => abs_nonneg _) ?_
  intro n
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  have h := decorrelate (Query.panel_ms J n) (m n) (loc n)
  rw [restrict_loss (local_panel J n)] at h
  exact h.trans (subset_loss (Query.panel_ms J n) (off n))

#print axioms split_mean

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
