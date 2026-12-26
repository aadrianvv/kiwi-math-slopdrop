import KiwiLean.R404.RingRoughRelocateLeaf

/-! Single separated terminal pairs suffice for all probes. An
overlap, a tiny bank, or a common part of the original terminals
is handled on the given coupling. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {G : ℕ → ℝ → Config} {E : Signal} {H : Probe}

theorem Reads.reverse_neg (h : Reads G (fun n => (E n)ᶜ)) : Reads G E := by
  simpa only [compl_compl] using h.neg

theorem Common.read (h : Common H) (law : Correct G) : Reads G H.read := by
  apply Reads.reverse_neg
  exact h.miss.read law (fun n =>
    ((H.core n).preimage (measurePreserving_shiftConfig critical _).measurable).compl)

theorem read_all_parts (parts : ∀ p ∈ H.P, ∀ q ∈ H.Q, Reads G (H.part p q)) :
    Reads G H.read := by
  let T (i : ↥H.P × ↥H.Q) (n : ℕ) := G n ⁻¹' H.part i.1 i.2 n
  have sm := eventCauchy_formula uniform T (fun i => parts _ i.1.property _ i.2.property)
    (fun f => ∃ j, f j = true)
  apply eventCauchy_congr _ sm
  refine Eventually.of_forall fun n => ?_
  ext x
  simp only [T,Set.mem_ofPred_eq,mem_preimage,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨p,hp,xp⟩,b,⟨q,hq,yq⟩,w⟩
    exact ⟨(⟨p,hp⟩,⟨q,hq⟩),a,xp,b,yq,w⟩
  rintro ⟨⟨p,q⟩,a,xp,b,yq,w⟩
  exact ⟨a,⟨_,p.property,xp⟩,b,⟨_,q.property,yq⟩,w⟩

theorem Complete.probe (ok : Complete G) (charts : DomainCharts)
    (work : ¬Common H → ∀ p ∈ H.crop.P, ∀ q ∈ H.crop.Q, Active H.crop p q →
      Accessible (H.crop.vote p q)) : Reads G H.read := by
  by_cases common : Common H
  · exact common.read ok.1
  rw [← H.crop_exact]
  apply read_all_parts
  intro p hp q hq
  have ms := H.crop.measurable p q
  by_cases big : Overlap H.crop p q
  · exact Reads.reverse_neg (big.absent.read ok.1 (fun n => (ms n).compl))
  by_cases a : Tiny H.crop p q
  · exact a.vanishes.read ok.1 ms
  by_cases b : Tiny H.crop q p
  · rw [Probe.reverse]
    exact b.vanishes.read ok.1 (H.crop.measurable q p)
  have read := ok.accessible charts (work common p hp q hq ⟨big,a,b⟩)
  unfold Probe.vote at read
  split at read
  · exact read
  exact Reads.reverse_neg read

theorem Complete.axial (ok : Complete G) (charts : DomainCharts)
    {M : PortalCutoff} (h : H ∈ portals (fun _ => 0) M ∪ panels) : Reads G H.read :=
  ok.probe charts (fun small p hp q hq a => required_accessible charts
    (M:=M) ⟨H,⟨h,small⟩,p,hp,q,hq,a,rfl⟩)

#print axioms Complete.axial
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
