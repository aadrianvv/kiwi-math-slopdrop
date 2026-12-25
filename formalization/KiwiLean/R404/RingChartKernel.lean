import KiwiLean.R404.RingChartControl
import KiwiLean.R404.RingNormalFamily
import KiwiLean.R404.RingBufferedImages

/-! # Actual rough-board conformal kernel, including every buffered interior room

One subsequence of actual marked-board charts gives a single univalent
normalized holomorphic limit. In every fixed compact subdisk, one common
threshold controls all pairs of open or closed ports with a fixed buffer;
it is an actual inclusion of image sets in both directions. The assertion
does not extend to an unbuffered contact on the unit circle. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Filter Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology NNReal BoundedContinuousFunction

theorem chart_kernel {V : ℕ → Set Site} (D : ∀ i, DiskMap (V i)) :
    ∃ H : ℂ → ℂ, ∃ u : ℕ → ℕ, StrictMono u ∧
    TendstoLocallyUniformlyOn (fun i => normalizedMap (D (u i))) H atTop (ball 0 1) ∧
    DifferentiableOn ℂ H (ball 0 1) ∧ H 0 = 0 ∧ deriv H 0 = 1 ∧ InjOn H (ball 0 1) ∧
    (∀ {r : ℝ}, r<1 → ∀ x y, ‖x‖≤r → ‖y‖≤r → dist x y ≤ 2/coreDepth r*dist (H x) (H y)) ∧
    ∀ r < 1, ∀ e > (0:ℝ), ∀ᶠ i in atTop, ∀ A B : Set ℂ, B ⊆ closedBall 0 r →
      (∀ x∈A, closedBall x e ⊆ B) → H '' A ⊆ normalizedMap (D (u i)) '' B ∧
        normalizedMap (D (u i)) '' A ⊆ H '' B := by
  let F (i : ℕ) := normalizedMap (D i)
  have diff (i : ℕ) : DifferentiableOn ℂ (F i) (ball 0 1) := (D i).regular.1.div_const _
  obtain ⟨H,u,mono,loc,unif,hd,hz,hs,inj,lower⟩ := normal_family_with_lower F
    (fun j i => roomMap (D i) (exhaust_lt_one j)) (fun _ _ _ => rfl)
    (fun j => chartLip (exhaust_lt_one j)) (fun j => coreBound (exhaustRadius j))
    (fun j i x => normalized_bound (D i) (exhaust_lt_one j) (mem_closedBall_zero_iff.mp x.2))
    (fun j i => room_map_lipschitz (D i) (exhaust_lt_one j)) diff
    (fun i => by simp only [F,normalizedMap,(D i).zero,zero_div]) (fun i => normalized_deriv_zero (D i))
    (fun r => 2/coreDepth r) (fun hr i => room_inverse (D i) hr)
  refine ⟨H,u,mono,loc,hd,hz,hs,inj,lower,?_⟩
  intro r hr e ep
  have dp : 0 < coreDepth r := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr) _) (by norm_num)
  exact simultaneous_buffered_images ep (div_pos (by norm_num : (0:ℝ)<2) dp)
    (closedBall_subset_ball hr) (fun i => diff (u i)) hd
    (fun i _ hx _ hy => room_inverse (D (u i)) hr _ _ (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy))
    (fun _ hx _ hy => lower hr _ _ (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)) (unif r hr)

#print axioms chart_kernel
end KiwiLean.R404.RingTransfer
