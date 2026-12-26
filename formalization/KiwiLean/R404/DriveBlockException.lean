import KiwiLean.R404.DriveBlockPacking
import KiwiLean.R404.DriveBlockGuard

/-! Eight supporting levels cover all exceptional active blocks.
They contribute only linearly many terms to a disjoint packing. -/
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


def active (D : Rect) (n t : ℕ) (z : Site) :=
  ∃ x ∈ boxAround z t, x ∈ (stretch D n).sites

def levels (T : Query) (n : ℕ) : Fin 8 → Bool × ℤ :=
  ![(true,T.D.xlo*n),(true,T.D.xhi*n),(false,T.D.ylo*n),(false,T.D.yhi*n),
    (true,T.P.xlo*n),(false,T.P.ylo*n),(true,T.Q.xlo*n),(false,T.Q.ylo*n)]

theorem clear_port (s : Exact.Segment P) (h : ¬ near true (P.xlo*n) t z)
    (k : ¬ near false (P.ylo*n) t z) : Disjoint (stretch P n).sites (boxAround z t) := by
  apply disjoint_left.mpr
  intro u m q
  rcases s with ⟨eq,_⟩|⟨eq,_⟩
  · have a : u.1 = P.xlo*n := le_antisymm (by simpa only [stretch,eq] using m.2.1) m.1
    exact h (a ▸ (mem_box.mp q).1)
  have a : u.2 = P.ylo*n := le_antisymm (by simpa only [stretch,eq] using m.2.2.2) m.2.2.1
  exact k (a ▸ (mem_box.mp q).2)

theorem clear {T : Query} (a : active T.D n t z)
    (off : ∀ i, ¬ near (levels T n i).1 (levels T n i).2 t z) :
    Room T n z t := by
  refine ⟨?_,clear_port T.geometry.src (off 4) (off 5),clear_port T.geometry.dst (off 6) (off 7)⟩
  obtain ⟨x,p,m⟩ := a
  intro y q
  have l : ¬ near true (T.D.xlo*n) t z := off 0
  have r : ¬ near true (T.D.xhi*n) t z := off 1
  have u : ¬ near false (T.D.ylo*n) t z := off 2
  have v : ¬ near false (T.D.yhi*n) t z := off 3
  rw [mem_box] at p q
  simp only [stretch,Rect.sites,mem_ofPred_eq] at m ⊢
  unfold near at l r u v p q
  omega

theorem exceptions {M : ℕ} {T : Query} (p : 0 < t) (sep : Separated F t)
    (pack : Bunched F t M) (a : ∀ z ∈ F, active T.D n t z) :
    (F.filter fun z => ¬ Room T n z t).card ≤ 8*(2*M+3) := by
  let G := fun i => F.filter (near (levels T n i).1 (levels T n i).2 t)
  have sub : (F.filter fun z => ¬ Room T n z t) ⊆ Finset.univ.biUnion G := by
    intro z m
    obtain ⟨l,no⟩ := Finset.mem_filter.mp m
    by_contra miss
    exact no (clear (a z l) (fun i h => miss
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨l,h⟩⟩)))
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  have one (i) (_ : i ∈ (Finset.univ : Finset (Fin 8))) : (G i).card ≤ 2*M+3 :=
    slice p sep pack _ _
  simpa using Finset.sum_le_sum one

#print axioms exceptions

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
