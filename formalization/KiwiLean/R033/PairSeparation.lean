import KiwiLean.R033.AdaptiveSmallEnd
import Mathlib.MeasureTheory.Measure.Support
/-! Genuine two-copy separation occurs for every non-degenerate real
coefficient law, including arbitrary atomic and asymmetric laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open ProbabilityTheory MeasureTheory Filter Set Real
open scoped ENNReal Topology
theorem iid_pair_separation (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c)):
    ∃a:ℝ, 0<a ∧ 0<(ν.prod ν).real (markedPairs a):=by
  obtain ⟨x,hx,y,hy,xy⟩ : ∃x∈ν.support,∃y∈ν.support,x<y :=by
    by_contra! h
    obtain ⟨c,hc⟩:=Measure.nonempty_support (NeZero.ne ν)
    apply nc c
    filter_upwards [ν.support_mem_ae] with t ht
    exact le_antisymm (h c hc t ht) (h t ht c hc)
  let a:ℝ:=(y-x)/3
  have ha:0<a:=by dsimp only [a];linarith
  let L:=Iio (x+a)
  let H:=Ioi (y-a)
  have pl:0<ν L:=(Measure.mem_support_iff_forall _).mp hx _ (Iio_mem_nhds (by linarith only [ha]))
  have pr:0<ν H:=(Measure.mem_support_iff_forall _).mp hy _ (Ioi_mem_nhds (by linarith only [ha]))
  have inc:L ×ˢ H ⊆ markedPairs a:=by
    intro w hw
    obtain ⟨hl,hh⟩:=hw
    change w.1<x+a at hl
    change y-a<w.2 at hh
    change a≤w.2-w.1
    dsimp only [a] at *;linarith
  refine ⟨a,ha,?_⟩
  apply lt_of_lt_of_le _ (measureReal_mono inc)
  rw [measureReal_prod_prod]
  exact mul_pos (ENNReal.toReal_pos pl.ne' (measure_ne_top _ _)) (ENNReal.toReal_pos pr.ne' (measure_ne_top _ _))

theorem iid_pair_separation_of_variance (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (hv:Var[(fun x:ℝ=>x);ν]≠0):∃a:ℝ,0<a ∧ 0<(ν.prod ν).real (markedPairs a):=by
  apply iid_pair_separation
  intro c hc
  apply hv
  rw [variance_congr hc]
  simp [variance,evariance]
#print axioms iid_pair_separation
#print axioms iid_pair_separation_of_variance
end KiwiLean.R033
