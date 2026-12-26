import KiwiLean.R405.FlatPhysicalDifferential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # The unscaled cone length density of the actual rational map
The norm of the polynomial differential forces the same positive multiplier
at every ordinary finite point, without presupposing a flat invariant metric. -/
namespace KiwiLean.R405.FlatDifferential
open Set Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

def unitDensity (N:ℕ) (D:ℂ[X]) (z:ℂ):ℝ:=1/(‖D.eval z‖^((N:ℝ)⁻¹))

theorem norm_multiplier {N:ℕ} (pn:0<N) {s d e c:ℂ} (nz:d≠0) (nt:e≠0)
    (h:s^N*d=c*e):‖s‖*(1/‖e‖^((N:ℝ)⁻¹))=‖c‖^((N:ℝ)⁻¹)*(1/‖d‖^((N:ℝ)⁻¹)):=by
  have E:=congrArg (fun w:ℂ=>‖w‖^((N:ℝ)⁻¹)) h
  simp only [norm_mul,norm_pow,Real.mul_rpow (pow_nonneg (norm_nonneg s) N) (norm_nonneg d),
    Real.mul_rpow (norm_nonneg c) (norm_nonneg e),Real.pow_rpow_inv_natCast (norm_nonneg s) pn.ne'] at E
  have dd:‖d‖^((N:ℝ)⁻¹)≠0:=(Real.rpow_pos_of_pos (norm_pos_iff.mpr nz) _).ne'
  have ee:‖e‖^((N:ℝ)⁻¹)≠0:=(Real.rpow_pos_of_pos (norm_pos_iff.mpr nt) _).ne'
  rw [←div_eq_mul_one_div,←div_eq_mul_one_div]
  exact (div_eq_div_iff ee dd).mpr E

theorem original_flat_length_scale (p:GenuineRationalPair) (u:S→ℕ)
    (fin:(marks u).Finite) (pos:∀z,0<u z) (flatChi:orbChi u fin=0)
    (flat:∀z,u (p.f z)=p.e z*u z):
    let T:=fin.toFinset
    let N:=∏w∈T,u w
    let D:=word T (debit N u) factor
    ∃lam:ℝ,0<lam ∧ ∀z,p.Q.eval z≠0 → D.eval z≠0 → D.eval (affineMap p z)≠0 →
       ‖deriv (affineMap p) z‖*unitDensity N D (affineMap p z)=lam*unitDensity N D z:=by
  classical
  let T:=fin.toFinset
  let N:=∏w∈T,u w
  obtain ⟨pn,_,c,cn,h⟩:=original_flat_differential p u fin pos flatChi flat
  refine ⟨‖c‖^((N:ℝ)⁻¹),Real.rpow_pos_of_pos (norm_pos_iff.mpr cn) _,?_⟩
  intro z nz d e
  exact norm_multiplier pn d e (h z nz)

#print axioms norm_multiplier
#print axioms original_flat_length_scale
end
end KiwiLean.R405.FlatDifferential