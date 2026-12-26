import KiwiLean.R404.RingRoughRelocateProbe

/-! A single rational-box coupling controls every moving angular
query and every marked portal query simultaneously. This also applies
to the two rounds of rounding in the actual mark placement. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {G : ℕ → ℝ → Config} {γ : ℝ} {k : ℕ}

theorem point_rate (gp : 0 < γ) (x : ℝ) :
    Slope (fun n => ⌊scale γ n * x⌋) (x*γ) := by
  have sm := (Slope.floor x).magnify gp
  simpa only [Slope,Function.comp_apply,scale,Banks.magnify,meshRadius,mul_comm x] using sm

theorem point_moving (gp : 0 < γ) (y : Tuple k) (i : Fin k) :
    Moving (fun n => points γ n y i) :=
  ⟨⟨_,point_rate gp (y i).1⟩,⟨_,point_rate gp (y i).2⟩⟩

theorem Complete.portal (ok : Complete G) (charts : DomainCharts)
    {z : ℕ → Site} (h : Moving z) {L : PortalCutoff} {E : Signal}
    (mem : E ∈ portalSignals meshRadius z L) : Reads G E := by
  simp only [portalSignals,mem_iUnion,mem_range] at mem
  obtain ⟨v,u,a,vu,ap,wide,C,cp,m,mp,q,rfl⟩ := mem
  let F := Rim.portalGrid v u vu
  let H := Banks.portal (fun _ => 0) F a C m q
  have yes : H ∈ portals (fun _ => 0) L := by
    simp only [portals,mem_iUnion,mem_range]
    exact ⟨v,u,a,vu,ap,wide,C,cp,m,mp,q,rfl⟩
  have read := (ok.shift h).axial charts (.inl yes)
  unfold H at read
  rw [portal_exact] at read
  simp only [zero_shift,Set.preimage_id] at read
  exact read

theorem Complete.portals (ok : Complete G) (charts : DomainCharts)
    {z : ℕ → Site} (h : Moving z) : Rim.PortalReads uniform G meshRadius z :=
  sample_portals (L:=fun _ _ _ _ => 1) (fun _ mem => ok.portal charts h mem)

#print axioms Complete.portals
#print axioms point_moving
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
