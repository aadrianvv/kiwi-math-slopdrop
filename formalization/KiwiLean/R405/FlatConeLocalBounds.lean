import KiwiLean.R405.FlatConeTwoCharts
import KiwiLean.R405.FlatLengthMultiplier
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! # The finite physical cone length prices in both sphere coordinates
The bounded regular factor is proved from polynomial continuity and its
nonvanishing center value. All cone exponents are strictly above −1;
no interval-length or bounded-price hypothesis is imported. -/
namespace KiwiLean.R405.FlatDifferential
open Set Filter Topology Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

theorem unit_density_factor (N a:ℕ) (D A:ℂ[X]) (v:ℂ)
    (eq:D=(X-C v)^a*A) (z:ℂ) : unitDensity N D z=
       (‖z-v‖^(-((a:ℝ)*(N:ℝ)⁻¹)))*unitDensity N A z:=by
  simp only [unitDensity,eq,eval_mul,eval_pow,eval_sub,eval_X,eval_C,norm_mul,norm_pow,
    Real.mul_rpow (pow_nonneg (norm_nonneg (z-v)) a) (norm_nonneg (A.eval z)),
    ←Real.rpow_natCast_mul (norm_nonneg (z-v)),Real.rpow_neg (norm_nonneg (z-v)),one_div,mul_inv_rev]
  simp only [mul_comm]

theorem local_cone_prices (N a:ℕ) (D A:ℂ[X]) (v:ℂ)
    (eq:D=(X-C v)^a*A) (nz:A.eval v≠0):
    ∃l L:ℝ,0<l ∧ 0<L ∧ ∀ᶠz in 𝓝 v,
      l*(‖z-v‖^(-((a:ℝ)*(N:ℝ)⁻¹)))≤unitDensity N D z ∧
      unitDensity N D z≤L*(‖z-v‖^(-((a:ℝ)*(N:ℝ)⁻¹))):=by
  let m:=unitDensity N A v
  have pm:0<m:=one_div_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr nz) _)
  have hc:ContinuousAt (unitDensity N A) v:=by
    unfold unitDensity
    apply continuousAt_const.div
    · exact (A.hasDerivAt v).continuousAt.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr nz))
    · exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr nz) _).ne'
  have e:∀ᶠz in 𝓝 v,unitDensity N A z∈Ioo (m/2) (m+1):=
    hc.tendsto.eventually (Ioo_mem_nhds (by change m/2<m;linarith) (by change m<m+1;linarith))
  refine ⟨m/2,m+1,by linarith,by linarith,?_⟩
  filter_upwards [e] with z h
  rw [unit_density_factor N a D A v eq z]
  have w:=Real.rpow_nonneg (norm_nonneg (z-v)) (-((a:ℝ)*(N:ℝ)⁻¹))
  exact ⟨by simpa only [mul_comm] using mul_le_mul_of_nonneg_right h.1.le w,
    by simpa only [mul_comm] using mul_le_mul_of_nonneg_right h.2.le w⟩

theorem physical_cone_exponent (N:ℕ) (positive:0<N) (u:S→ℕ)
    (up:∀w,0<u w) (dv:∀w,u w∣N) (v:S):
    -1< -((debit N u v:ℝ)*(N:ℝ)⁻¹) ∧ -((debit N u v:ℝ)*(N:ℝ)⁻¹)≤0:=by
  have h:(debit N u v:ℝ)<(N:ℝ):=by exact_mod_cast actual_debit_lt N positive u up dv v
  have n:(0:ℝ)<N:=by exact_mod_cast positive
  have h1:(debit N u v:ℝ)/(N:ℝ)<1:=(div_lt_one n).mpr h
  constructor
  · rw [←div_eq_mul_inv];linarith
  · exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr n.le))

#print axioms local_cone_prices
#print axioms physical_cone_exponent
end
end KiwiLean.R405.FlatDifferential