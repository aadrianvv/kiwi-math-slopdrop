import KiwiLean.R404.RingChartKernel
import KiwiLean.R404.RingNoisyRooms
import KiwiLean.R404.RingPhysicalMesh

/-! # Kernel convergence for the closed-hexagon digitizations themselves

One fixed limiting chart and one sequence of scales work for all rooms.
Comparisons are inclusions of the *whole touched hexagonal cells*, not
just center tests, point samples or Hausdorff limits of outlines. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Filter Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem chart_kernel_hexes {V : ℕ → Set Site} (D : ∀ i, DiskMap (V i))
    (large : Tendsto (fun i => radius (V i)) atTop atTop) :
    ∃ H : ℂ → ℂ, ∃ u : ℕ → ℕ, StrictMono u ∧
    TendstoLocallyUniformlyOn (fun i => normalizedMap (D (u i))) H atTop (ball 0 1) ∧
    DifferentiableOn ℂ H (ball 0 1) ∧ H 0 = 0 ∧ deriv H 0 = 1 ∧ InjOn H (ball 0 1) ∧
    ∀ r < 1, ∀ e > (0:ℝ), ∀ᶠ i in atTop, ∀ A B : Set ℂ, B ⊆ closedBall 0 r →
      (∀ x∈A, closedBall x e ⊆ B) →
      hexTouch (radius (V (u i))) (H '' A) ⊆ normalizedMap (D (u i)) '' B ∧
      hexTouch (radius (V (u i))) (normalizedMap (D (u i)) '' A) ⊆ H '' B := by
  obtain ⟨H,u,mono,loc,hd,hz,hs,inj,lower,_⟩ := chart_kernel D
  refine ⟨H,u,mono,loc,hd,hz,hs,inj,?_⟩
  intro r hr e ep
  have full := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp loc
    (closedBall 0 r) (closedBall_subset_ball hr) (isCompact_closedBall _ _)
  have dp : 0 < coreDepth r := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr) _) (by norm_num)
  exact simultaneous_digitized_rooms ep (div_pos (by norm_num : (0:ℝ)<2) dp)
    (closedBall_subset_ball hr) (fun i => (D (u i)).regular.1.div_const _) hd
    (fun i _ hx _ hy => room_inverse (D (u i)) hr _ _ (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy))
    (fun _ hx _ hy => lower hr _ _ (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy))
    full (fun i => 2/radius (V (u i))) ((large.comp mono.tendsto_atTop).const_div_atTop 2)
    (fun i => hexTouch (radius (V (u i)))) (fun i => hexTouch_mesh (D (u i)).pos)

#print axioms chart_kernel_hexes
end KiwiLean.R404.RingTransfer
