import KiwiLean.S0003.SobolevCoreClosure
import KiwiLean.S0003.RayleighForm
import Mathlib.Analysis.InnerProductSpace.LinearMap
/-! Bind the relaxed energy to the repository's exact variational Form interface.
The space of this form is its genuine finite-energy domain with the inherited
ambient Hilbert norm, not the entire L² space, where energy need not be finite. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
open scoped RealInnerProductSpace
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {G:Set (V×ℝ)} {one:V} (h:CoreEpigraph G one)
include h

theorem closed_energy_gap {mass g:ℝ}
    (core:∀z∈G,g*(‖z.1‖^2-(inner ℝ one z.1)^2/mass)≤z.2) (u:h.domain):
    g*(‖(u:V)‖^2-(inner ℝ one (u:V))^2/mass)≤h.energy u:=by
  apply le_csInf u.property
  have cc:IsClosed {z:V×ℝ|g*(‖z.1‖^2-(inner ℝ one z.1)^2/mass)≤z.2}:=isClosed_le (by fun_prop) continuous_snd
  exact fun _ ht=>closure_minimal (fun z hz=>core z hz) cc ht

def coreRayleigh {mass g:ℝ} (mp:0<mass) (gp:0<g) (mv:‖one‖^2=mass)
    (core:∀z∈G,g*(‖z.1‖^2-(inner ℝ one z.1)^2/mass)≤z.2) :Rayleigh.Form h.domain where
  V:=mass
  vol:=mp
  g:=g
  gap:=gp
  one:=⟨one,h.has_one⟩
  mean:=mass⁻¹ • ((innerSL ℝ one).toLinearMap.comp h.domain.subtype)
  energy:=fun z=>h.energy (z:V)
  nn:=h.energy_nn
  hom:=h.energy_smul
  shift:=h.energy_one_minus
  normalized:=by
    change mass⁻¹*inner ℝ one one=1
    rw [real_inner_self_eq_norm_sq,mv,inv_mul_cancel₀ mp.ne']
  lower:=by
    intro f
    change mass*(mass⁻¹*inner ℝ one (f:V))^2≤‖(f:V)‖^2
    have cs:|inner ℝ one (f:V)|^2≤(‖one‖*‖(f:V)‖)^2:=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (abs_real_inner_le_norm _ _)
    rw [sq_abs,mul_pow,mv] at cs
    calc
      _ = (inner ℝ one (f:V))^2/mass:=by field_simp [mp.ne']
      _ ≤ _ :=by rw [div_le_iff₀ mp];simpa only [mul_comm] using cs
  poincare:=by
    intro f
    change ‖(f:V)‖^2≤mass*(mass⁻¹*inner ℝ one (f:V))^2+h.energy (f:V)/g
    have a:=closed_energy_gap h core f
    have b:mass*(mass⁻¹*inner ℝ one (f:V))^2=(inner ℝ one (f:V))^2/mass:=by
      field_simp [mp.ne']
    rw [b,←sub_le_iff_le_add',le_div_iff₀ gp]
    simpa only [mul_comm] using a

#print axioms closed_energy_gap
#print axioms coreRayleigh
end KiwiLean.S0003
