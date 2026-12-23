import KiwiLean.R404.Dec23GPSSwitchNetwork

/-! Exact finite network readout *for every real time in the signed window*
of the true truncated triangular process. The vertices are initially
important sites with a possible activation by time T in the whole physical
frame. The network is fixed throughout the window: only its vertex bits
change, not its wires or boundary-side attachments. -/
noncomputable section
open Real Set Function Relation Metric
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSNetwork

theorem finite_frame {R : ℝ} (rp : 0<R) (r : ℝ) (Q : Quad Plane) : (frame R r Q).Finite := by
  have K : IsCompact (rectangle Q) := coe_rectK Q ▸ (rectK Q).isCompact
  let V := cthickening r (rectangle Q)
  refine ((exact_local_tiles rp).finite V K.cthickening).subset ?_
  intro i hi
  exact ⟨scaled R i,thickening_subset_cthickening r _ (hi (center_mem_tile _ _)),center_mem_tile _ _⟩

def markedVertices {R rate T : ℝ} (rp : 0<R) (r : ℝ) (Q : Quad Plane) (hr : 0≤rate) (ht : 0≤T)
    (keep : Config→Set Site) (m : Marks) : Finset Site :=
  ((finite_frame rp r Q).toFinset).filter (fun i => i∈keep (splitField m).1 ∧
    (markFrame (activatedBias rate T hr ht) m).2 i=true)

theorem true_switch_network {R rate T : ℝ} (rp : 0<R) (r : ℝ) (Q : Quad Plane) (hr : 0≤rate) (ht : 0≤T)
    (keep : Config→Set Site) (m : Marks) :
    let F := markedVertices rp r Q hr ht keep m
    let D := frame R r Q
    let N := layout F (background F D (splitField m).1) (endTiles R Q false) (endTiles R Q true)
    ∀s∈Icc (-T) T,signedCut rate hr keep m s∈tubeEvent R r Q ↔ N.accepts (active F D (signedCut rate hr keep m s)) := by
  intro F D N s hs
  apply network_of_fixed_background
  rintro i ⟨room,notF⟩
  apply Eq.symm
  by_contra changed
  have activated := (signed_window_allowed hr ht keep m hs).2.1 i changed
  have kept : i∈keep (splitField m).1 := by
    by_contra miss
    exact changed (by simp only [signedCut,ite_eq_right miss])
  exact notF (Finset.mem_filter.mpr ⟨(finite_frame rp r Q).mem_toFinset.mpr room,kept,activated⟩)

/-- The physical charted event and its buffered version sandwich the
network calculation, with actual terminal sets on both ends. -/
theorem network_guard {R r rate T : ℝ} (rp : 0<R) (small : (4/3:ℝ)/R<r) (Q : Quad Plane)
    (hr : 0≤rate) (ht : 0≤T) (keep : Config→Set Site) (m : Marks) :
    let F := markedVertices rp r Q hr ht keep m
    let D := frame R r Q
    let N := layout F (background F D (splitField m).1) (endTiles R Q false) (endTiles R Q true)
    ∀s∈Icc (-T) T,
      (crossed (region R (signedCut rate hr keep m s)) Q → N.accepts (active F D (signedCut rate hr keep m s))) ∧
      (N.accepts (active F D (signedCut rate hr keep m s)) → almostCrossed (region R (signedCut rate hr keep m s)) r Q) := by
  intro F D N s hs
  let w := signedCut rate hr keep m s
  have H := true_switch_network rp r Q hr ht keep m s hs
  refine ⟨fun yes => H.mp (discrete_of_crossed rp small Q w yes),fun net => ?_⟩
  obtain ⟨K,compact,conn,inside,L,J⟩ := tube_of_discrete rp Q w (H.mpr net)
  refine ⟨K,compact,conn,inside,?_,?_⟩
  · obtain ⟨z,k,side⟩:=L;exact ⟨z,k,self_subset_thickening (by have := div_pos (by norm_num : (0:ℝ)<4/3) rp;linarith) _ side⟩
  · obtain ⟨z,k,side⟩:=J;exact ⟨z,k,self_subset_thickening (by have := div_pos (by norm_num : (0:ℝ)<4/3) rp;linarith) _ side⟩

#print axioms true_switch_network
#print axioms network_guard
end KiwiLean.R404.Triangular.GPSPlane
