import KiwiLean.R404.Dec25CorridorSeamBits
import KiwiLean.R404.TriangularGridOrient

/-! A horizontal shear must not resample the percolation configuration.
All horizontal seam terminals are pulled back with that same physical
coloring; one may therefore iterate vertical and horizontal seam reads
in one joint experiment. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set

def swapSet (A : Set Site) : Set Site := (Prod.swap:Site→Site) ⁻¹' A

theorem swap_walk {U : Set Site} {x y : Site} (w : Walk U x y) :
    Walk (swapSet U) x.swap y.swap := by
  have H:=w.orient_of_mapsTo true false (V:=swapSet U) (by
    intro z hz
    change z.swap.swap∈U
    simpa only [Prod.swap_swap] using hz)
  exact H

theorem swap_across (U P Q : Set Site) :
    across U P Q ↔ across (swapSet U) (swapSet P) (swapSet Q) := by
  constructor
  · rintro ⟨x,xp,y,yq,w⟩
    exact ⟨x.swap,by change x.swap.swap∈P; simpa using xp,y.swap,by change y.swap.swap∈Q; simpa using yq,swap_walk w⟩
  rintro ⟨x,xp,y,yq,w⟩
  have back : Walk U x.swap y.swap := (swap_walk w).mono (by
    intro z hz
    change z.swap.swap∈U at hz
    simpa using hz)
  exact ⟨x.swap,xp,y.swap,yq,back⟩

theorem swapped_room_read {D P Q : Set Site} {lo hi : ℤ} (le : lo≤hi)
    {ι : Type*} {patch wide : ι→Set Site} {side : ι→Bool}
    (cover : ∀ a∈swapSet P,∀z∈swapSet Q,∀b x,Walk (swapSet D) a x → Walk (swapSet D) x z →
             x.1=rail lo hi b → ∃j,side j=b ∧ x∈patch j)
    (glue : Relay (swapSet D) patch wide)
    (ps : TerminalSafe (swapSet P) patch wide) (qs : TerminalSafe (swapSet Q) patch wide)
    (separate : ∀i j,side j= !(side i) → Disjoint (patch j) (wide i)) :
    across D P Q ↔ accepts side (bits (fun b=>swapSet D∩room lo hi b)
      (swapSet P) (swapSet Q) patch side) :=
  (swap_across D P Q).trans ((seam_oracle le cover glue ps qs separate).trans (read_bits ..))

#print axioms swap_across
#print axioms swapped_room_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
