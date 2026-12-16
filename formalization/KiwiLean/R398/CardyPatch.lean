import KiwiLean.R398.CardyMarks

/-!
# Uniform local bounds for the Cardy expansion

The same fixed neighborhood controls the cotangent vector field, the
differential and its Lipschitz constant, and the pure tip curvature.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

structure Patch (p : Triple) (r L : ℝ) : Prop where
  positive : 0 < r
  one : 1 ≤ L
  inside : closedBall p r ⊆ chart
  vector : ∀ z ∈ closedBall p r, ‖field z‖ ≤ L
  bound : ∀ z ∈ closedBall p r, ‖fderiv ℝ Phi z‖ ≤ L
  differential : ∀ z ∈ closedBall p r, ∀ y ∈ closedBall p r,
    ‖fderiv ℝ Phi z - fderiv ℝ Phi y‖ ≤ L * ‖z-y‖
  tip : ∀ z ∈ closedBall p r, ∀ y ∈ closedBall p r,
    |curvature z - curvature y| ≤ L * ‖z-y‖

theorem exists_patch {p : Triple} (h : p ∈ chart) : ∃ r L, Patch p r L := by
  have fld : ContinuousAt field p :=
    continuousAt_pi.mpr fun i => (coordinate_smooth h i).continuousAt
  have df : ContDiffAt ℝ 1 (fderiv ℝ Phi) p := (Phi_smooth h).fderiv_right (by norm_num)
  obtain ⟨K,U,un,dL⟩ := df.exists_lipschitzOnWith
  obtain ⟨J,V,vn,cL⟩ := (curvature_smooth h).exists_lipschitzOnWith
  let L : ℝ := 1 + ‖field p‖ + ‖fderiv ℝ Phi p‖ + K + J
  have l : 1 ≤ L := by
    unfold L
    linarith [norm_nonneg (field p),norm_nonneg (fderiv ℝ Phi p),K.coe_nonneg,J.coe_nonneg]
  have k : (K:ℝ) ≤ L := by
    unfold L
    linarith [norm_nonneg (field p),norm_nonneg (fderiv ℝ Phi p),J.coe_nonneg]
  have j : (J:ℝ) ≤ L := by
    unfold L
    linarith [norm_nonneg (field p),norm_nonneg (fderiv ℝ Phi p),K.coe_nonneg]
  have f : ‖field p‖ < L := by
    unfold L
    linarith [norm_nonneg (fderiv ℝ Phi p),K.coe_nonneg,J.coe_nonneg]
  have d : ‖fderiv ℝ Phi p‖ < L := by
    unfold L
    linarith [norm_nonneg (field p),K.coe_nonneg,J.coe_nonneg]
  have near : ∀ᶠ z in 𝓝 p,
      z ∈ chart ∧ z ∈ U ∧ z ∈ V ∧ ‖field z‖ < L ∧ ‖fderiv ℝ Phi z‖ < L :=
    (eventually_mem_set.mpr (chart_open.mem_nhds h)).and
      ((eventually_mem_set.mpr un).and ((eventually_mem_set.mpr vn).and
        ((fld.norm.eventually_lt continuousAt_const f).and
          (df.continuousAt.norm.eventually_lt continuousAt_const d))))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp near
  have ok := (closedBall_subset_ball (by linarith : r/2 < r) (x := p)).trans sub
  refine ⟨r/2,L,by positivity,l,fun z hz => (ok hz).1,fun z hz => (ok hz).2.2.2.1.le,
    fun z hz => (ok hz).2.2.2.2.le,?_,?_⟩
  · intro z hz y hy
    exact (dL.norm_sub_le (ok hz).2.1 (ok hy).2.1).trans
      (mul_le_mul_of_nonneg_right k (norm_nonneg _))
  · intro z hz y hy
    rw [← Real.norm_eq_abs]
    exact (cL.norm_sub_le (ok hz).2.2.1 (ok hy).2.2.1).trans
      (mul_le_mul_of_nonneg_right j (norm_nonneg _))

theorem shift_norm (z : Triple) (w : ℝ) : ‖shift z w-z‖ = |w| := by
  rw [shift,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,norm_one,mul_one,Real.norm_eq_abs]

theorem shift_distance (z : Triple) (w : ℝ) : dist (shift z w) z = |w| := by
  rw [dist_eq_norm,shift_norm]

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
