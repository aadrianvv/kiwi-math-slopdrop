import KiwiLean.R398.PeelChord
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Differentiating a continuous primitive on a smooth arc

A primitive of the derivative on a small ball differs from the disk
primitive by a constant in the open lens. Both are continuous, so this
identity holds on the intervening arc as well.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Boundary
open scoped Topology
noncomputable section

theorem derivative_constant {f : ℂ → ℂ} {U : Set ℂ} (conv : Convex ℝ U)
    (df : ∀ z ∈ U, HasDerivAt f 0 z) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) : f z = f w := by
  have cmp := conv.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (df z hz).differentiableAt)
    (C := 0) (by intro a ha;rw [(df a ha).deriv,norm_zero]) hw hz
  rw [zero_mul] at cmp
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm cmp (norm_nonneg _)))

theorem boundary_slope {F d : ℂ → ℂ} (cont : ContinuousOn F (closedBall 0 1))
    (df : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (d z) z)
    {t : ℝ} {r : ℝ} (rp : 0 < r)
    (reg : DifferentiableOn ℂ d (ball (direction t) r)) :
    HasDerivAt (fun s => F (direction s)) (d (direction t) * (direction t * Complex.I)) t := by
  let U := ball (direction t) r
  let D := ball (0:ℂ) 1
  let C := closedBall (0:ℂ) 1
  obtain ⟨P,hP⟩ := reg.isExactOn_ball
  have pc : ContinuousOn P U := fun _ hz => (hP _ hz).continuousAt.continuousWithinAt
  have sub : U ∩ C ⊆ closure (U ∩ D) := by
    unfold C
    rw [← closure_ball _ one_ne_zero]
    exact isOpen_ball.inter_closure
  have unit_mem (s : ℝ) : direction s ∈ C := by rw [mem_closedBall,dist_zero_right,unit]
  have zmem : direction t ∈ U ∩ C := ⟨mem_ball_self rp,unit_mem t⟩
  obtain ⟨z,hz⟩ := (closure_nonempty_iff.mp ⟨_,sub zmem⟩)
  let A := fun u => F u - P u
  have slope (u : ℂ) (hu : u ∈ U ∩ D) : HasDerivAt A 0 u := by
    have h := (df u hu.2).sub (hP u hu.1)
    rw [sub_self] at h
    exact h
  have old : EqOn A (fun _ => A z) (U ∩ D) := fun _ hu =>
    derivative_constant ((convex_ball _ _).inter (convex_ball _ _)) slope hu hz
  have new := old.of_subset_closure
    ((cont.mono inter_subset_right).sub (pc.mono inter_subset_left))
    continuousOn_const (inter_subset_inter_right _ ball_subset_closedBall) sub
  have eq : (fun s => F (direction s)) =ᶠ[𝓝 t] fun s => P (direction s) + A z := by
    have mem : ∀ᶠ s in 𝓝 t, direction s ∈ U :=
      (continuous_circleMap 0 1).continuousAt.preimage_mem_nhds (ball_mem_nhds _ rp)
    filter_upwards [mem] with s hs
    have value : F (direction s) - P (direction s) = A z := new ⟨hs,unit_mem s⟩
    exact (sub_eq_iff_eq_add'.mp value)
  exact (((hP _ zmem.1).comp t (hasDerivAt_circleMap 0 1 t)).add_const (A z)).congr_of_eventuallyEq eq

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
