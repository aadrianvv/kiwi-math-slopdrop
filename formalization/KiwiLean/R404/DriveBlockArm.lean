import KiwiLean.R404.DriveBlockObserved

/-! Examining an entire block from a remote terminal costs an
ordinary one-arm event. The bound is uniform in the radius of the
block and in the original board. -/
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


theorem arm_cost {δ : ℝ} (p : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 20 ≤ t → ∀ U S b z, Disjoint S (boxAround z (K*t)) →
      (crit).real (queried (ask U S b) (boxAround z t)) ≤ δ := by
  obtain ⟨K,k,m⟩ := critical_boxArm_small δ p
  obtain ⟨L,_,w⟩ := critical_boxArmBlack_small δ p
  let R := (K+L)*2
  have a : 1 ≤ R := by unfold R;omega
  refine ⟨R,a,?_⟩
  intro t ht U S b z dis
  have far (u) (s : u ∈ S) : u ∉ boxAround z (R*t) := disjoint_left.mp dis s
  have hit {u v} (h : u ∈ boxAround z t) (e : adjacent v u) : v ∈ boxAround z (2*t) := by
    have hu : latticeDist z u ≤ t := h
    have hv := adjacent_latticeDist_le_one (adjacent_symm e)
    have tri := latticeDist_triangle z u v
    change latticeDist z v ≤ _
    omega
  have no {u} (h : u ∈ boxAround z t) (s : u ∈ S) : False :=
    far u s ((show latticeDist z u ≤ t from h).trans (Nat.le_mul_of_pos_left _ a))
  have gap (i) (v : i ≤ K+L) : i*(2*t) ≤ R*t := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v)
  cases b
  · refine (measureReal_mono ?_).trans (w z (2*t) _ (by omega) (gap L (by omega)))
    intro ω e
    obtain ⟨u,h,s|⟨x,s,y,q,path⟩⟩ := member.mp e
    · exact (no h s).elim
    refine ⟨y,hit h q,x,far x s,(walk_reverse path).mono ?_⟩
    intro i l
    change (!ω i) = true
    simp [show ω i = false from l.2]
  refine (measureReal_mono ?_).trans (m z (2*t) _ (by omega) (gap K (by omega)))
  intro ω e
  obtain ⟨u,h,s|⟨x,s,y,q,path⟩⟩ := member.mp e
  · exact (no h s).elim
  exact ⟨y,hit h q,x,far x s,(walk_reverse path).mono fun _ i => i.2⟩

#print axioms arm_cost

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
