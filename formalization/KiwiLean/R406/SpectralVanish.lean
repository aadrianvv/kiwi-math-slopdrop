import KiwiLean.R406.SpectralDeflate
import KiwiLean.R406.SectorCover

/-! Quadratic growth along one tilted ray is impossible for a nonzero
defect multiplier. Dividing by the order at zero gives three decaying
rays with subcritical gaps. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {U V : ℂ → ℂ} {m : ℕ}

lemma deflated_decay (e : ∀ z, U z = z^m * V z) (p : 3 ≤ m)
    {B a : ℝ} (h : ∀ r : ℝ, 1 ≤ r → ‖U (ray a r)‖ ≤ B*r^2) :
    RayDecay V a := by
  have L : Tendsto (fun r : ℝ => B/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ L
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have rp := zero_lt_one.trans_le hr
  have T := h r hr
  rw [e,norm_mul,norm_pow,norm_ray rp.le] at T
  rw [le_div_iff₀ rp]
  apply (mul_le_mul_iff_left₀ (pow_pos rp 2)).mp
  have K := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr p) (norm_nonneg (V (ray a r)))
  linarith

lemma multiplier_zero (d : Differentiable ℂ U)
    (r : ∀ z, U (rot α*z) = -rot (π/5) * U z)
    (s : Small U) (t : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → ‖U (rot (π/5)*↑x)‖ ≤ B*x^2) :
    ∀ z, U z = 0 := by
  by_contra! h
  obtain ⟨m,V,dv,n,e⟩ := Fold.remove_origin d h
  obtain ⟨B,_,H⟩ := t
  have p := three_le_of_char (char_limit dv n e r)
  have R (z : ℂ) : ‖U (rot (2*α)*z)‖ = ‖U z‖ := by
    rw [two_mul,rot_add,mul_assoc,r,r]
    simp
  have mid (x : ℝ) (hx : 1 ≤ x) : ‖U (ray 0 x)‖ ≤ B*x^2 := by
    have L := R (rot (π/5)*↑x)
    rw [←mul_assoc,←rot_add,show 2*α+π/5=π by unfold α;ring,rot_pi,neg_one_mul] at L
    rw [ray,rot_zero,mul_one,L]
    exact H x hx
  have dl : RayDecay V (-(2*α)) := by
    apply deflated_decay (B := B) e p
    intro x hx
    rw [←R,rot_ray,neg_add_cancel]
    exact mid x hx
  have dr : RayDecay V (2*α) := by
    apply deflated_decay (B := B) e p
    intro x hx
    have L := R (ray 0 x)
    rw [rot_ray,zero_add] at L
    rw [L]
    exact mid x hx
  have dm := deflated_decay (B := B) e p mid
  exact n (three_rays_zero (a := 2*α) one_pos (by linarith [α_pos]) (by linarith [α_lt])
    (by linarith [α_lt]) (by unfold α;linarith [pi_pos])
    (deflated_order dv e s) dv dl dm dr 0)

end SpectralData
end KiwiLean.R406
