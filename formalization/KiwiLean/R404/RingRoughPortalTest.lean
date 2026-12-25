import KiwiLean.R404.RingRoughPortal

/-! The same two rows work for the disk on either side of the
approximation. No exceptional radius or estimate for boundary
continuity is required for the outer terminal. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Nolin Nolin.Gates RimRead
open scoped Classical

variable {l r h s : ℕ} {U V : ℝ} {D : Set Site} {u : Config}

def portTest {l : ℕ} (D : Set Site) (r : ℕ) (u : Config) (q : RoadIndex l) : Prop :=
  port D r u q.1 q.2.1 (match q.2.2 with
    | none => portEdge D
    | some a => secondGate r a)

def passPorts (l r : ℕ) (D : Set Site) (u : Config) : Prop :=
  roadAnswer (l:=l) (fun q => decide (portTest D r u q))

theorem ports_in (scale : RoadScale l r h s V) (lo : inside V ⊆ D) (hi : D ⊆ inside (U-1))
    (hit : observe l r U u) : passPorts l r D u := by
  obtain ⟨b,L,order,arms,no⟩ := hit
  simp only [passPorts,roadAnswer,decide_eq_true_eq]
  refine ⟨b,L,order,fun i => port_lower scale lo hi (arms i),?_⟩
  have sub : D ⊆ inside U := fun _ hz => lt_of_lt_of_le (show euclideanRadius _ < U-1 from hi hz) (sub_le_self U zero_le_one)
  rintro i j ne col a ⟨left,right⟩
  exact no i j ne col a ⟨port_mono sub left,port_mono sub right⟩

theorem ports_out (scale : RoadScale l r h s V) (lo : inside V ⊆ D)
    (hit : passPorts l r D u) : observe l r V u := by
  simp only [passPorts,roadAnswer,decide_eq_true_eq] at hit
  obtain ⟨b,L,order,arms,no⟩ := hit
  refine ⟨b,L,order,fun i => port_upper scale lo (arms i),?_⟩
  rintro i j ne col a ⟨left,right⟩
  exact no i j ne col a ⟨port_mono lo left,port_mono lo right⟩

#print axioms ports_in
#print axioms ports_out
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
