import KiwiLean.R404.TriangularArmTranslation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! An actual spatial average at arbitrary signed bias; the normalization
cancels the number of sample sites exactly, without taking a geometric
density limit or assuming weak convergence of a cluster ensemble. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory
open scoped ENNReal Topology Classical BigOperators

def spatialKernel (a:ℝ)(A:Finset Site)(φ:Config→ℝ)(ω:Config):ℝ:=
  a/(A.card:ℝ)*∑x∈A,φ (shiftConfig x ω)

theorem spatialKernel_mean (p:Icc (0:ℝ) 1)(a:ℝ)(A:Finset Site)(ap:0<A.card)
    (φ:Config→ℝ)(hφ:Integrable φ (siteLaw p)):
    (∫ω,spatialKernel a A φ ω ∂siteLaw p)=a*(∫ω,φ ω ∂siteLaw p):=by
  let μ:=siteLaw p
  have I (x:Site):Integrable (fun ω=>φ (shiftConfig x ω)) μ:=
    (measurePreserving_shiftConfig p x).integrable_comp_of_integrable hφ
  have one (x:Site):(∫ω,φ (shiftConfig x ω) ∂μ)=∫ω,φ ω ∂μ:=by
    let H:=measurePreserving_shiftConfig p x
    have M:AEStronglyMeasurable φ (Measure.map (shiftConfig x) μ):=H.map_eq.symm ▸ hφ.aestronglyMeasurable
    exact (integral_map H.measurable.aemeasurable M).symm.trans (congrArg (fun m:Measure Config=>∫ω,φ ω ∂m) H.map_eq)
  change (∫ω,a/(A.card:ℝ)*(∑x∈A,φ (shiftConfig x ω)) ∂μ)=_
  rw [integral_const_mul,integral_finsetSum A (fun x _=>I x)]
  simp_rw [one]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have np:(A.card:ℝ)≠0:=(Nat.cast_pos.mpr ap).ne'
  field_simp [np]

#print axioms spatialKernel_mean
end KiwiLean.R404.Triangular.RecordCross
end
