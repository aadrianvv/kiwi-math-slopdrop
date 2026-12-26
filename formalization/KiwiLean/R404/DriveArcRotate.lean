import KiwiLean.R404.DriveArcRun
import KiwiLean.R404.DriveProbeVote

/-! The Euclidean clearance observable is invariant under rotation
of both sets. The pointed images of a fixed compact probe converge
uniformly when the physical tip direction converges. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

theorem rotated {u : ℂ} (unit : ‖u‖ = 1) (A B : Set ℂ) :
    clearance ((fun z => u*z) '' A) ((fun z => u*z) '' B) = clearance A B := by
  let f := fun z => u*z
  have nz := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  have iso (z w) : dist (f z) (f w) = dist z w := by
    unfold f
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,unit,one_mul]
  have equiv (r : ℝ) : thickening r (f '' A) ⊆ f '' B ↔ thickening r A ⊆ B := by
    constructor
    · intro sub z hz
      obtain ⟨x,hx,p⟩ := mem_thickening_iff.mp hz
      obtain ⟨y,hy,e⟩ := sub (mem_thickening_iff.mpr ⟨_,mem_image_of_mem f hx,
        (iso z x).trans_lt p⟩)
      exact (mul_left_cancel₀ nz e) ▸ hy
    intro sub w hw
    obtain ⟨_,⟨x,hx,rfl⟩,p⟩ := mem_thickening_iff.mp hw
    have eq : f (u⁻¹*w) = w := mul_inv_cancel_left₀ nz w
    rw [← eq,iso] at p
    exact ⟨_,sub (mem_thickening_iff.mpr ⟨x,hx,p⟩),eq⟩
  unfold clearance
  change sSup {r : ℝ | r ∈ Icc (0:ℝ) 1 ∧ thickening r (f '' A) ⊆ f '' B} = _
  simp_rw [equiv]

theorem rotated_limit {K : Set ℂ} (h : Probe K) {v : ℕ → ℂ} {u : ℂ}
    (unit : ∀ n, ‖v n‖ = 1) (dir : Tendsto v atTop (𝓝 u)) :
    TendstoUniformlyOn (fun n z => (v n)⁻¹*scaled n z) (fun z => u⁻¹*radial z) atTop K := by
  have norm : ‖u‖ = 1 := tendsto_nhds_unique dir.norm
    (tendsto_const_nhds.congr fun n => (unit n).symm)
  have inv := dir.inv₀ (norm_ne_zero_iff.mp (norm.trans_ne one_ne_zero))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e ep
  have p := half_pos ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_scaled h.comp h.sub) _ p,
    Metric.tendsto_nhds.mp inv _ p,fits h.comp h.sub] with n near small ok z hz
  have le : ‖scaled n z‖ ≤ 1 := (mem_ball_zero_iff.mp ((charts n).onto (ok hz))).le
  apply (dist_triangle _ (u⁻¹*scaled n z) _).trans_lt
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,← sub_mul,norm_mul,norm_inv,norm,
    inv_one,one_mul,norm_mul,← dist_eq_norm,← dist_eq_norm,dist_comm u⁻¹]
  exact ((add_lt_add (near z hz) ((mul_le_of_le_one_right dist_nonneg le).trans_lt small))).trans_eq
    (add_halves _)

#print axioms rotated_limit

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
