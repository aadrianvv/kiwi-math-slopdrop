import KiwiLean.R404.Dec25CorridorSeamCorners
import KiwiLean.R404.Dec25CorridorSparseObstruction
import KiwiLean.R404.Dec25CorridorLocalGate
import KiwiLean.R398.CardyBoxPower

/-! Native local certificate for sewing two polygonal rooms. Every failed
regular gate costs a balanced four-arm, not an unrestricted two-arm; every
exceptional wall/corner costs only one ordinary macroscopic arm of either
colour. Both are tests in the original critical experiment. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger MeasureTheory KiwiLean.R398.Arm
open scoped Classical
variable {ι κ : Type*}

private theorem either_match (u : Config) (b : Bool) (x : Site) (r H : ℕ) :
    across (openSites (sameColour b u)) (boxAround x r) (boxAround x H)ᶜ →
      u∈BoxArm x r H ∪ BoxArmBlack x r H := by
  intro hit
  cases b
  · exact .inr hit
  · exact .inl hit

theorem sparse_room_exact {D P Q : Set Site} {lo hi : ℤ} (le : lo≤hi)
    (u : Config) (b : Bool) (c : ι→Site) (side : ι→Bool) (k : κ→Site)
    {r h a H : ℕ} (size : r+2≤h) (buffer : ∀ i,boxAround (c i) (h+1)⊆D)
    (cover : ∀ b x,x∈D → x.1=rail lo hi b →
      (∃i,side i=b ∧ x∈boxAround (c i) r) ∨ ∃j,x∈boxAround (k j) a)
    (apart : BankGap P Q (fun j=>boxAround (k j) H))
    (ps : TerminalSafe P (fun i=>boxAround (c i) r) (fun i=>boxAround (c i) (h+1)))
    (qs : TerminalSafe Q (fun i=>boxAround (c i) r) (fun i=>boxAround (c i) (h+1)))
    (dist : ∀i j,side j = !(side i) → Disjoint (boxAround (c j) r) (boxAround (c i) (h+1)))
    (safe : ∀i,¬shellArms 2 u (c i) (r+2) h)
    (out : ∀j,u∉BoxArm (k j) a H ∪ BoxArmBlack (k j) a H) :
    let U:=D∩openSites (sameColour b u)
    across U P Q ↔ read (fun v=>U∩room lo hi v) P Q (fun i=>boxAround (c i) r) side := by
  dsimp only
  have relay:=physical_gate_relay u b c r h size buffer safe
  rw [←sameColour_sites u b] at relay
  apply seam_oracle le _ relay ps qs dist
  exact covered_away_from_corners cover apart (fun j hit=>out j (either_match u b (k j) a H hit))

#print axioms sparse_room_exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

