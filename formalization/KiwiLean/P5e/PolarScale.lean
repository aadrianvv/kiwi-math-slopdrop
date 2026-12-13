import KiwiLean.P5e.PolarLine

/-! The Euclidean Laplacian of a degree-zero function is homogeneous
of degree minus two. This will allow testing the eigen-equation only
on the unit sphere, even though harmonicity is needed on the cone. -/
namespace KiwiLean.P5e.Cone.Mesh.Polar
open Filter Finset InnerProductSpace Laplacian
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : E} {r : ℝ}

theorem ray_scale (r : ℝ) (x v : E) (t : ℝ) :
    ray (r • x) (r • v) t = r • ray x v t := by
  rw [ray,ray,smul_add,smul_comm t r]

theorem Angular.first_scale (h : Angular f) (hr : 0 < r)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ f (r • x)) (v : E) :
    first f (r • v) (r • x) = first f v x := by
  refine (first_line hg _).unique ((first_line hf v).congr_of_eventuallyEq ?_)
  exact Eventually.of_forall (fun t ↦ (congrArg f (ray_scale r x v t)).trans (h r hr _))

theorem Angular.second_scale (h : Angular f) (hr : 0 < r)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 f (r • x)) (v : E) :
    r^2 * second f v (r • x) = second f v x := by
  have he : second f (r • v) (r • x) = second f v x := by
    refine (second_line hg _).unique ((second_line hf v).congr_of_eventuallyEq ?_)
    filter_upwards [(ray_tendsto x v).eventually (hf.eventually (by simp)),
      (ray_tendsto (r • x) (r • v)).eventually (hg.eventually (by simp))] with t ht ht'
    rw [ray_scale] at ht' ⊢
    exact h.first_scale hr (ht.differentiableAt (by simp))
      (ht'.differentiableAt (by simp)) v
  rw [← he]
  simp only [second,map_smul,smul_apply,smul_eq_mul]
  ring

theorem Angular.laplace_scale [FiniteDimensional ℝ E]
    (h : Angular f) (hr : 0 < r) (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 f (r • x)) :
    r^2 * Δ f (r • x) = Δ f x := by
  let b := stdOrthonormalBasis ℝ E
  rw [← sum_second b,← sum_second b,mul_sum]
  exact sum_congr rfl (fun i _ ↦ h.second_scale hr hf hg (b i))

#print axioms Angular.laplace_scale
end
end KiwiLean.P5e.Cone.Mesh.Polar
