import KiwiLean.P5e.SpectralSphere
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! Compact rotation averaging. Haar pushforward along any fixed
unit vector gives exactly normalized Euclidean surface measure. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set TopologicalSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

abbrev HaarGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := unitary (E →L[ℝ] E)

instance rot_compact : CompactSpace (HaarGroup E) := by
  refine isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset
    isClosed_unitary ?_)
  intro T hT
  rw [mem_closedBall,dist_zero_right]
  exact T.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul,ContinuousLinearMap.norm_map_of_mem_unitary hT]

def rotations (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Measure (HaarGroup E) :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts (HaarGroup E))

instance rot_prob : IsProbabilityMeasure (rotations E) :=
  ⟨Measure.haarMeasure_self⟩

instance rot_inv : (rotations E).IsMulLeftInvariant := by
  unfold rotations
  infer_instance

def orbitPoint (u : Surface E) (T : HaarGroup E) : Surface E :=
  ⟨T.val u.val,mem_sphere_zero_iff_norm.mpr ((Unitary.norm_map T _).trans
    (mem_sphere_zero_iff_norm.mp u.property))⟩

theorem orbitPoint_continuous (u : Surface E) : Continuous (orbitPoint u) := by
  unfold orbitPoint
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem orbitPoint_map (u : Surface E) :
    (rotations E).map (orbitPoint u) = angle E := by
  have hm := (orbitPoint_continuous u).measurable
  let : IsProbabilityMeasure ((rotations E).map (orbitPoint u)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply identify
  intro T x y h r _
  let U : HaarGroup E := Unitary.linearIsometryEquiv.symm T
  have he : orbitPoint u ⁻¹' ball x r = (fun V ↦ U * V) ⁻¹' (orbitPoint u ⁻¹' ball y r) := by
    ext V
    change dist (V.val u.val) x.val < r ↔ dist (T (V.val u.val)) y.val < r
    rw [← h,T.isometry.dist_eq]
  rw [Measure.map_apply hm measurableSet_ball,Measure.map_apply hm measurableSet_ball,
    he,measure_preimage_mul]

def radial (f : E → ℝ) (z : E) := ∫ T : HaarGroup E, f (T.val z) ∂rotations E

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem radial_zero (f : E → ℝ) : radial f 0 = f 0 := by
  simp [radial]

theorem radial_sphere {f : E → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    {z : E} (hz : z ∈ sphere (0:E) r) :
    radial f z = ∫ u : Surface E, f (r • u.val) ∂angle E := by
  let u : Surface E := ⟨r⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mem_sphere_zero_iff_norm.mp hz,
      inv_mul_cancel₀ hr.ne'])⟩
  rw [← orbitPoint_map u,integral_map (orbitPoint_continuous u).measurable.aemeasurable
    (show Continuous (fun w : Surface E ↦ f (r • w.val)) by fun_prop).aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun T ↦ ?_
  change f (T.val z) = f (r • T.val (r⁻¹ • z))
  rw [← map_smul,smul_inv_smul₀ hr.ne']

#print axioms orbitPoint_map
#print axioms radial_sphere
end
end KiwiLean.P5e.Cone.Caps
