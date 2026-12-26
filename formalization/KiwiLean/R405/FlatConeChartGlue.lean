import KiwiLean.R405.FlatConeTwoCharts
import KiwiLean.R405.FlatLengthMultiplier
/-! # Exact coordinate-change equality for the physical spherical cone scale
The reciprocal chart uses the actual infinity factor, so its overlap law
contains precisely the square of the coordinate modulus, even in the presence
of a cone at infinity. The equality is valid at finite marked points as
well, using the same totalized real-power convention in both coordinates. -/
namespace KiwiLean.R405.FlatDifferential
open Set Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

theorem change_flat_chart (T:Finset S) (a:S→ℕ) (N:ℕ)
    (pn:0<N) (total:(∑w∈T,a w)=2*N) (t:ℂ) (nz:t≠0):
    unitDensity N (word T a inverseFactor) t =
      (‖t‖^2)⁻¹*unitDensity N (word T a factor) t⁻¹:=by
  simp only [unitDensity,ordered_chart_word T a t nz,total,pow_mul,norm_mul,norm_pow,
    Real.mul_rpow (pow_nonneg (pow_nonneg (norm_nonneg t) 2) N) (norm_nonneg _),
    Real.pow_rpow_inv_natCast (pow_nonneg (norm_nonneg t) 2) pn.ne',
    one_div,mul_inv_rev]
  ac_rfl

theorem intrinsic_flat_chart (u:S→ℕ) (fin:(marks u).Finite)
    (pos:∀z,0<u z) (flatChi:orbChi u fin=0) (t:ℂ) (nz:t≠0):
    let T:=fin.toFinset
    let N:=∏w∈T,u w
    unitDensity N (word T (debit N u) inverseFactor) t =
       (‖t‖^2)⁻¹*unitDensity N (word T (debit N u) factor) t⁻¹:=by
  classical
  let T:=fin.toFinset
  let N:=∏w∈T,u w
  have off (w:S) (notmem:w∉T):u w=1:=by
    by_contra ne
    exact notmem (fin.mem_toFinset.mpr ne)
  obtain ⟨pn,dv⟩:=common_weight_scale u T pos off
  exact change_flat_chart T (debit N u) N pn (exact_degree_from_euler u fin pos N dv flatChi) t nz

#print axioms change_flat_chart
#print axioms intrinsic_flat_chart
end
end KiwiLean.R405.FlatDifferential
