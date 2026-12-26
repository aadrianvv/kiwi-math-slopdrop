import KiwiLean.R404.DriveOutsideOpposite
import KiwiLean.R404.Dec25CorridorLocalGate

/-! A hole can affect any exterior-to-exterior read only on a balanced
four-arm event on the original, unaltered field. All interior
configurations and both colours are covered by the same event. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Outside
variable {U V A B L S J K : Set Site}

open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSRoom.Signals

open Corridor ArmMenger
variable {r t : ℕ}

def active (U V A B : Set Site) (b : Bool) (ω : Config) :=
  let L := exterior V U ω b
  ¬ across L A B ∧ (port L U A).Nonempty ∧ (port L U B).Nonempty

theorem arms (size : r+3 ≤ t) (inside : U ⊆ boxAround c r)
    (room : boxAround c (t+1) ⊆ V) (left : Disjoint A (boxAround c (t+1)))
    (right : Disjoint B (boxAround c (t+1)))
    (h : active U V A B b ω) : shellArms 2 ω c (r+3) t := by
  let L := exterior V U ω b
  obtain ⟨no,⟨x,u,a,pa,i,p,e⟩,⟨y,v,d,pd,j,q,f⟩⟩ := h
  let w := fun z => if z ∈ U then false else sameColour b ω z
  have eq : openSites w = Uᶜ ∩ bit ω b := by
    ext z
    by_cases m : z ∈ U
    · simp [w,openSites,m]
    change w z = true ↔ _
    rw [show w z = sameColour b ω z by simp [w,m]]
    simp only [mem_inter_iff,mem_compl_iff,m,not_false_eq_true,true_and]
    exact Set.ext_iff.mp (sameColour_sites ω b) z
  have sub : L ⊆ openSites w := by
    rw [eq]
    exact fun _ h => ⟨h.1.2,h.2⟩
  have small {x y : Site} (m : x ∈ U) (s : adjacent y x) : y ∈ boxAround c (r+1) :=
    (latticeDist_triangle c x y).trans
      (Nat.add_le_add (inside m) (adjacent_latticeDist_le_one (adjacent_symm s)))
  have miss : ¬Walk (openSites w ∩ boxAround c (t+1)) i j := by
    rw [eq]
    intro l
    exact no ⟨a,pa,d,pd,(p.trans (l.mono (V:=L) fun _ k => ⟨⟨room k.2,k.1.1⟩,k.1.2⟩)).trans
      (walk_reverse q)⟩
  obtain ⟨C⟩ := failed_gate_shell (r:=r+1) (t:=t) (by omega) (small u e) (small v f)
    (disjoint_left.mp left pa) (disjoint_left.mp right pd) ((walk_reverse p).mono sub)
    ((walk_reverse q).mono sub) miss
  have four : shellArms 2 (sameColour b ω) c (r+3) t := by
    refine ⟨{C with colored := ?_}⟩
    intro k z hz
    obtain ⟨⟨col,out⟩,high⟩ := C.colored k hz
    have o : z ∉ U := fun m => out ((show latticeDist c z ≤ r from inside m).trans
      (show r ≤ r+1+2-1 by omega))
    refine ⟨⟨?_,out⟩,high⟩
    cases k <;> simpa only [Pivotal.pivotalColors,Sum.elim_inl,Sum.elim_inr,openSites,mem_ofPred_eq,
      w,ite_eq_right o] using col
  cases b
  · exact (flip_balanced ω _ _ _).mp four
  exact four

#print axioms arms

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
