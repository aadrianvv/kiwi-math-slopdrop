import KiwiLean.S0003.GroundGap
import KiwiLean.S0003.ScalarDecay
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Dissipation and the ground projection for the heat evolution
of the constant function. The hypotheses do not include a
higher-mode decay estimate or a spectral decomposition. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
open scoped RealInnerProductSpace
namespace Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Q : Form F} {K : Submodule ℝ F}

def Ground.coef (h : Ground Q K) (t : ℝ) :=
  exp (-bottom Q K*t) * Q.mean h.φ

structure Flow (h : Ground Q K) where
  u : ℝ → F
  trace : ∀ t, 0 < t → u t ∈ K
  bounded : ∀ t, 0 ≤ t → ‖u t‖^2 ≤ Q.V
  projection : ∀ t, 0 ≤ t → ⟪u t,h.φ⟫ = h.coef t * Q.V
  dissipation : ∀ t, 0 < t → HasDerivAt (fun s => ‖u s‖^2) (-2 * Q.energy (u t)) t

namespace Flow

variable {h : Ground Q K} (A : Flow h)

def rest (t : ℝ) := A.u t - h.coef t • h.φ

lemma rest_orthogonal {t : ℝ} (p : 0 ≤ t) : ⟪A.rest t,h.φ⟫ = 0 := by
  rw [rest,inner_sub_left,A.projection t p,real_inner_smul_left,real_inner_self_eq_norm_sq,
    h.mass,sub_self]

lemma rest_sq {t : ℝ} (p : 0 ≤ t) :
    ‖A.rest t‖^2 = ‖A.u t‖^2 - (h.coef t)^2 * Q.V := by
  rw [rest,norm_sub_sq_real,real_inner_smul_right,A.projection t p,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,h.mass]
  ring

lemma rest_energy {t : ℝ} (p : 0 < t) :
    Q.energy (A.rest t) = Q.energy (A.u t) - bottom Q K * (h.coef t)^2 * Q.V := by
  rw [rest,sub_eq_add_neg,← neg_smul,h.weak (A.u t) (A.trace t p),A.projection t p.le,h.first]
  ring

lemma rest_deriv {t : ℝ} (p : 0 < t) :
    HasDerivAt (fun s => ‖A.rest s‖^2) (-(2 * Q.energy (A.rest t))) t := by
  have H := ((((hasDerivAt_id' t).const_mul (-bottom Q K)).exp.mul_const
    (Q.mean h.φ)).pow 2).mul_const Q.V
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s => ‖A.u s‖^2 - (h.coef s)^2 * Q.V) ?_ ?_
  swap
  · filter_upwards [lt_mem_nhds p] with s sp using A.rest_sq (le_of_lt sp)
  apply (A.dissipation t p |>.sub H).congr_deriv
  rw [A.rest_energy p]
  unfold Ground.coef
  ring

theorem rest_decay (small : bottom Q K < Q.g) {t : ℝ} (p : 0 ≤ t) :
    ‖A.rest t‖ ≤ √Q.V * exp (-Q.g*t) := by
  have H := scalar_decay (f := fun s => ‖A.rest s‖^2)
    (E := fun s => 2 * Q.energy (A.rest s)) (a := 2*Q.g) (V := Q.V)
    (fun s sp => by
      rw [A.rest_sq sp]
      exact (sub_le_self _ (mul_nonneg (sq_nonneg _) Q.vol.le)).trans (A.bounded s sp))
    (fun _ sp => A.rest_deriv sp)
    (fun s sp => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.orthogonal_gap small
        (K.sub_mem (A.trace s sp) (K.smul_mem _ h.trace)) (A.rest_orthogonal sp.le))
        (by norm_num)) p
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt Q.vol.le,← exp_nat_mul]
  convert H using 3
  push_cast
  ring

end Flow
end Rayleigh
end KiwiLean.S0003
