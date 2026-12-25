import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic
/-! # Every prescribed angular window contains a good mark
Selection rather than uniform pointwise continuity is sufficient for the
moving marked-quad experiment. All bounds below use the original arc length
and make no shape or rectifiability assumption about its physical image. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Filter Real Metric Complex MeasureTheory
theorem choose_good_phase {F:ℂ→ℝ} (cont:ContinuousOn F (sphere 0 1))
    (non:∀z∈sphere (0:ℂ) 1,0≤F z) {b L:ℝ} (bp:0<b) (bmax:b≤2*π)
    (tiny:2*π*circleAverage F 0 1<b*L) (a:ℝ):
    ∃θ∈Icc a (a+b),F (circleMap 0 1 θ)<L := by
  let G:=fun s:ℝ=>F (circleMap 0 1 (s+a))
  have angle:Continuous (fun s:ℝ=>circleMap 0 1 (s+a)):=
    (continuous_circleMap 0 1).comp (continuous_id.add continuous_const)
  have hits:∀s:ℝ,circleMap 0 1 (s+a)∈sphere (0:ℂ) 1:=fun s=>circleMap_mem_sphere _ zero_le_one _
  have g : Continuous G:=cont.comp_continuous angle hits
  have gnon:∀s,0≤G s:=fun s=>non _ (hits s)
  by_contra! none
  have part:b*L≤∫s in 0..b,G s:=by
    have cone:IntervalIntegrable (fun _:ℝ=>L) volume 0 b:=intervalIntegrable_const
    have cm:=intervalIntegral.integral_mono_on bp.le cone (g.intervalIntegrable ..)
      (fun s (hs:s∈Icc 0 b)=>none (s+a) ⟨by linarith only [hs.1],by linarith only [hs.2]⟩)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using cm
  have whole:=intervalIntegral.integral_mono_interval (le_rfl:0≤(0:ℝ)) bp.le bmax
    (Filter.Eventually.of_forall gnon) (g.intervalIntegrable (μ:=volume) ..)
  have ident:circleAverage F 0 1=(2*π)⁻¹*(∫s in 0..2*π,G s):=by
    exact Real.circleAverage_eq_integral_add (f:=F) (c:=0) (R:=1) a
  rw [ident,mul_inv_cancel_left₀ (by positivity : 2*π≠0)] at tiny
  linarith only [part,whole,tiny]
#print axioms choose_good_phase
end KiwiLean.R404.RingTransfer
