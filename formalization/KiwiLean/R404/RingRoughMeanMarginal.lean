import KiwiLean.R404.RingRoughMeanCompare

/-! The averaged joint criterion already implies ordinary
convergence of each marginal. For the negative color, undo the
complement before using the one-sided estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
variable {f : ℕ → ℝ} {v : ℝ} {D P Q : Rect}

theorem Mean.complement (avg : Mean f v) : Mean (fun n => 1-f n) (1-v) := by
  refine (avg.const_sub 1).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  have pos : 0 < (n:ℝ) := by exact_mod_cast np
  simp only [total,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,sub_div,div_self pos.ne']

def Averaged : Prop :=
  ∀ F : Finset Signal, (∀ E ∈ F, E ∈ segments) →
    ∃ v, Mean (fun n => mass (common F n)) v

theorem Averaged.single (avg : Averaged) {E : Signal} (mem : E ∈ segments) :
    ∃ v, Mean (fun n => mass (E n)) v := by
  have eq (n) : common {E} n = E n := by ext; simp [common]
  simpa only [eq] using avg {E} (by simpa only [Finset.mem_singleton,forall_eq] using mem)

theorem mass_compl {A : Set Config} (h : MeasurableSet A) : mass Aᶜ = 1-mass A := by
  simp only [mass,measureReal_compl h,probReal_univ]

theorem Averaged.marginal (avg : Averaged) (h : Geometry D P Q) (b : Bool) :
    ∃ v, Tendsto (fun n => mass (link D P Q b n)) atTop (𝓝 v) := by
  obtain ⟨v,pay⟩ := avg.single (E:=event D P Q b)
    ⟨D,P,Q,b,h.size,h.first,h.last,h.src,h.dst,h.off,rfl⟩
  cases b
  · have eq (n) : 1-mass (event D P Q false n) = mass (link D P Q false n) := by
      change 1-mass (link D P Q false n)ᶜ = _
      rw [link,mass_compl (path_ms ..),sub_sub_cancel]
    refine ⟨1-v,(h.slow false).limit ?_⟩
    simpa only [eq] using pay.complement
  exact ⟨v,(h.slow true).limit pay⟩

#print axioms Averaged.marginal
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
