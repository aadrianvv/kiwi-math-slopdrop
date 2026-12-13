import KiwiLean.P5e.SpectralRadial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Taking the trace commutes with the Haar average because rotation
of a real orthonormal basis is again orthonormal. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {z : E} {r : ℝ}

theorem radial_continuous (hf : Continuous f) (z : E) :
    Continuous (radial (fun y ↦ f (z + y))) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact ((orbitA_on (z := z) (r := ‖x‖+1) hf).avg_cont isOpen_ball).continuousAt
    (isOpen_ball.mem_nhds (by simp))

private theorem rotation_integrable {F : Type*} [NormedAddCommGroup F]
    (g : HaarGroup E → F) (h : Continuous g) : Integrable g (rotations E) :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem radial_trace (hf : ContDiffOn ℝ 2 f (ball z r)) (hc : Continuous f)
    {x : E} (hx : x ∈ ball (0:E) r) :
    Δ (radial (fun y ↦ f (z + y))) x = ∫ T : HaarGroup E, Δ f (z + T.val x) ∂rotations E := by
  let b := stdOrthonormalBasis ℝ E
  let C := orbitC f z x
  have hh : Continuous C := (orbitC_on hf).slice hx
  have hi := rotation_integrable C (by exact hh)
  have hc' (v : E) : Continuous (fun T ↦ C T v) := by fun_prop
  have hg (v : E) : (∫ T, C T ∂rotations E) v v = ∫ T, C T v v ∂rotations E := by
    have hi' := rotation_integrable (fun T ↦ C T v) (by exact hc' v)
    rw [ContinuousLinearMap.integral_apply hi,ContinuousLinearMap.integral_apply hi']
  have he (v : E) : Continuous (fun T ↦ C T v v) := by fun_prop
  have ht (T : HaarGroup E) :
      ∑ i, C T (b i) (b i) = Δ f (z + T.val x) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (b.map (Unitary.linearIsometryEquiv T))]
    exact Finset.sum_congr rfl fun i _ ↦ (iteratedFDeriv_two_apply f (z + T.val x)
      ![T.val (b i),T.val (b i)]).symm
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply,radial_second hf hc hx]
  change ∑ i, (∫ T, C T ∂rotations E) (b i) (b i) = _
  simp_rw [hg]
  rw [← integral_finsetSum _ (fun i _ ↦ (he (b i)).integrable_of_hasCompactSupport
    (.of_compactSpace _) (μ := rotations E))]
  exact integral_congr_ae (ae_of_all _ ht)

theorem radial_harmonic (hf : HarmonicOnNhd f (ball z r)) (hc : Continuous f) :
    HarmonicOnNhd (radial (fun y ↦ f (z + y))) (ball (0:E) r) := by
  intro x hx
  refine ⟨(radial_C2 hf.contDiffOn hc).contDiffAt (isOpen_ball.mem_nhds hx),?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [radial_trace hf.contDiffOn hc hy]
  have he (T : HaarGroup E) : Δ f (z + T.val y) = 0 :=
    (hf _ (rot_ball hy z T)).2.self_of_nhds
  simp [he]

theorem radial_center (hf : ContDiffOn ℝ 2 f (ball z r)) (hc : Continuous f)
    (hr : 0 < r) (ha : radial (fun y ↦ f (z + y)) =ᶠ[𝓝 (0:E)] fun _ ↦ f z) :
    Δ f z = 0 := by
  have he := (laplacian_congr_nhds ha).self_of_nhds
  rw [radial_trace hf hc (mem_ball_self hr),laplacian_const] at he
  simpa using he

#print axioms radial_center
#print axioms radial_harmonic
end
end KiwiLean.P5e.Cone.Caps
