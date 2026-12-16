import KiwiLean.R398.CardyTip

/-!
# Moving the three marks under the cotangent vector field

The differential of the observable along this vector field cancels
three times its pure second tip derivative, pointwise in the chart.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

def transport (z : Triple) (t : ℝ) := z + t • field z

@[simp] theorem transport_zero (z : Triple) : transport z 0 = z := by simp [transport]

theorem transport_deriv (z : Triple) : HasDerivAt (transport z) (field z) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (field z)).const_add z

theorem transport_coord {z : Triple} (h : z ∈ chart) (i : Fin 3) :
    HasDerivAt (fun t => field (transport z t) i)
      (-(1+field z i ^ 2)/2 * field z i) 0 := by
  have d : HasDerivAt (fun t => transport z t i) (field z i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (field z i)).const_add (z i)
  apply ((half_cot (show transport z 0 i ∈ Ioo (0:ℝ) (2*π) from by
    rw [transport_zero];exact h.1 i)).comp 0 d).congr_deriv
  rw [transport_zero]
  rfl

theorem transport_ratio {z : Triple} (h : z ∈ chart) :
    HasDerivAt (ratio ∘ transport z) (-speed z * (B z+C z+D z)) 0 := by
  have b : HasDerivAt (B ∘ transport z) (-(1+B z^2)/2*B z) 0 := transport_coord h 0
  have c : HasDerivAt (C ∘ transport z) (-(1+C z^2)/2*C z) 0 := transport_coord h 1
  have d : HasDerivAt (D ∘ transport z) (-(1+D z^2)/2*D z) 0 := transport_coord h 2
  have p := denom_pos h
  have e : ((B ∘ transport z) - (D ∘ transport z)) 0 ≠ 0 := by
    simpa only [Pi.sub_apply,Function.comp_apply,transport_zero] using p.ne'
  apply ((c.sub d).div (b.sub d) e).congr_deriv
  simp only [Pi.sub_apply,Function.comp_apply,transport_zero,speed,ratio]
  field_simp
  ring

theorem transport_Phi {z : Triple} (h : z ∈ chart) :
    HasDerivAt (Phi ∘ transport z) (-3 * curvature z) 0 := by
  have h₀ : transport z 0 ∈ chart := by rwa [transport_zero]
  apply ((G_deriv (ratio_range h₀)).comp 0 (transport_ratio h)).congr_deriv
  rw [transport_zero,curvature,a,k]
  ring

theorem field_identity {z : Triple} (h : z ∈ chart) :
    fderiv ℝ Phi z (field z) = -3 * curvature z := by
  have h₀ : transport z 0 ∈ chart := by rwa [transport_zero]
  have d := ((Phi_smooth h₀).differentiableAt (by norm_num)).hasFDerivAt
  have q := (d.comp_hasDerivAt 0 (transport_deriv z)).unique (transport_Phi h)
  rwa [transport_zero] at q

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
