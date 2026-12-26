import KiwiLean.R404.DriveRootMap
import KiwiLean.R404.DriveRootLift
import KiwiLean.R404.TileCharts

/-! Re-rooting a physical boundary arc preserves the full site coloring.
Both endpoints and every exposed midpoint are transported by the same lift. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric Boundary
namespace Recenter

open SC.Grid
variable {U W : Set Site} {c x y : Site} {z : ℂ}
open TileDomain.Mapping

variable (D : Pointed U) (F : Pointed (shift U c))

def switch (a d z : ℂ) := (mob a d)⁻¹ * mob a z

def Aligned := ∀ z ∈ closure (tileRegion (shift U c)),
  F.relative z = switch (D.project (center c)) D.d (D.project (center c+z))

theorem aligned (dom : Domain U) (m : c ∈ U) :
    ∃ G : Pointed (shift U c), Aligned D G := by
  obtain ⟨E⟩ := domain_charts _ (domain dom m)
  obtain ⟨u,unit,val⟩ := identify D E m
  refine ⟨⟨E,u⁻¹ * mob (D.project (center c)) D.d,?_⟩,?_⟩
  · rw [norm_mul,norm_inv,unit,mob_unit (small D m) D.unit,inv_one,mul_one]
  intro z hz
  simp only [Pointed.relative,switch,val z hz,mul_inv_rev,inv_inv,mul_assoc]

variable {D F}

theorem Aligned.edge (h : Aligned D F) (m : c ∈ U) (t : ℝ) :
    center c + F.edge (lift (D.project (center c)) D.d t) = D.edge t := by
  let a := D.project (center c)
  let z := F.edge (lift a D.d t)
  have hz : z ∈ closure (tileRegion (shift U c)) := frontier_subset_closure (F.edge_mem _)
  have old := ((toward (U:=U) (c:=c)).closure (by fun_prop)) hz
  have sm : ‖a‖ < 1 := small D m
  have ne := norm_ne_zero_iff.mp ((mob_unit sm D.unit).trans_ne one_ne_zero)
  have eq := h z hz
  change F.relative (F.edge _) = (mob a D.d)⁻¹ * mob a (D.project (center c+z)) at eq
  rw [F.relative_edge] at eq
  have moved := congrArg (mob a D.d * ·) eq
  rw [mul_inv_cancel_left₀ ne,← lift_eval sm D.unit] at moved
  have p := congrArg (mob (-a)) moved
  rw [mob_back sm (unit_turn D.unit _).le,
    mob_back sm (mem_closedBall_zero_iff.mp (D.toDiskMap.project_closure old))] at p
  exact (D.right old).symm.trans (congrArg D.map p.symm)

theorem Aligned.paint (h : Aligned D F) (m : c ∈ U) {w : ℝ} (p : Painting D W w) :
    Painting F (shift W c) (lift (D.project (center c)) D.d w) := by
  have sm := small D m
  refine ⟨lift_range sm D.unit p.range,corner_shift (c:=c) ?_,corner_shift (c:=c) ?_,?_,?_⟩
  · have eq := h.edge m 0
    rw [lift_zero] at eq
    rw [eq];exact p.tip
  · rw [h.edge m];exact p.last
  · exact disjoint_left.mpr fun _ hv hw => disjoint_left.mp p.separate hv hw
  intro i j e
  let t := D.offset (middle (c+i) (c+j))
  have ok : t ∈ Ioc 0 (2*π) := ⟨D.offset_pos _,D.offset_le _⟩
  have eq : F.edge (lift (D.project (center c)) D.d t) = middle i j := by
    apply add_left_cancel (a:=center c)
    rw [h.edge m,← middle_shift]
    exact D.edge_offset (exposed e).mem
  change c+j ∈ W ↔ _
  rw [p.sides _ _ (exposed e),← eq,F.offset_edge (lift_range sm D.unit ok)]
  exact ((lift_mono sm D.unit).lt_iff_lt (Ioc_subset_Icc_self ok)
    (Ioc_subset_Icc_self p.range)).symm

#print axioms aligned
#print axioms Aligned.paint

end Recenter

end
end KiwiLean.R404.Triangular.Drive
