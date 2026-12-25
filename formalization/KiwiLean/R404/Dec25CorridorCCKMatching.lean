import KiwiLean.R404.Dec25CorridorCommonRoomLimit
import Mathlib.Topology.MetricSpace.Closeds

/-! The matching event in Camia--Conijn--Kiss, equation (5):
the same bijection must match every individual macroscopic component.
No measurable selection, labelled ordering, or convergence of primitive
connection indicators is assumed. The empty ensemble is allowed. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal Topology
variable {E:Type*} [MetricSpace E]

def matched (A B:Compacts (NonemptyCompacts E))(r:ℝ):Prop :=
  ∃ e:(↥A)≃(↥B),∀x,dist x.val (e x).val<r

theorem edist_le_of_matched {A B:Compacts (NonemptyCompacts E)}{r:ℝ}
    (m:matched A B r):edist A B≤ENNReal.ofReal r := by
  obtain ⟨e,price⟩:=m
  rw [Compacts.edist_eq]
  apply Metric.hausdorffEDist_le_of_mem_edist
  · intro x hx
    let i:↥A:=⟨x,hx⟩
    exact ⟨(e i).val,(e i).property,by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (price i).le⟩
  · intro x hx
    let j:↥B:=⟨x,hx⟩
    let i:=e.symm j
    have d:dist i.val x<r:=by simpa only [i,e.apply_symm_apply,j] using price i
    exact ⟨i.val,i.property,by rw [edist_dist,dist_comm]; exact ENNReal.ofReal_le_ofReal d.le⟩

theorem convergence_of_CCK_matching {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    (F:ℕ→Ω→Compacts (NonemptyCompacts E))(G:Ω→Compacts (NonemptyCompacts E))
    (cck:∀ r:ℝ,0<r→Tendsto (fun n=>μ {ω|¬matched (F n ω) (G ω) r}) atTop (𝓝 0)) :
    TendstoInMeasure μ F atTop G := by
  apply tendstoInMeasure_of_ne_top
  intro ε pos fin
  have realpos:0<ε.toReal:=ENNReal.toReal_pos pos.ne' fin
  have h:0<ε.toReal/2:=by positivity
  have lim:=cck (ε.toReal/2) h
  have lt:ENNReal.ofReal (ε.toReal/2)<ε:=by
    calc ENNReal.ofReal (ε.toReal/2) < ENNReal.ofReal ε.toReal := (ENNReal.ofReal_lt_ofReal_iff realpos).mpr (by linarith)
         _ = ε := ENNReal.ofReal_toReal fin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _=>zero_le)
  intro n
  apply measure_mono
  rintro ω bad good
  exact bad.not_gt ((edist_le_of_matched good).trans_lt lt)

#print axioms edist_le_of_matched
#print axioms convergence_of_CCK_matching
end KiwiLean.R404.GPSRoom
end

