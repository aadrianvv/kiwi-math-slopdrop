import KiwiLean.R007.ExactLatticeWeakPair

/-! A probability law with scale-squared two-step Lipschitz control
has scale-inverse *uniform* adjacent atom prices, even when its
single-atom prices oscillate perfectly with parity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped ENNReal NNReal Topology

theorem uniform_paired_atom_cap (μ:ProbabilityMeasure ℕ) {s C:ℝ} (sp:2≤s)(cp:0≤C)
    (grad:∀j:ℕ,s^2*|(μ:Measure ℕ).real {j+2}-(μ:Measure ℕ).real {j}|≤C) (j:ℕ):
    s*((μ:Measure ℕ).real {j}+(μ:Measure ℕ).real {j+1})≤4+C:=by
  let k:=⌊s⌋₊
  let p:=fun l:ℕ=>(μ:Measure ℕ).real {l}
  have s0:0<s:=by linarith
  have K:(k:ℝ)≤s:=Nat.floor_le s0.le
  have L:s<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have kp:0<(k:ℝ):=by linarith
  have kn:0<k:=by exact_mod_cast kp
  have sK:s≤2*(k:ℝ):=by linarith
  have square:0<s^2:=sq_pos_of_pos s0
  have G:∀l,|p (l+2)-p l|≤C/s^2:=by
    intro l;apply (le_div_iff₀ square).mpr;simpa only [p,mul_comm] using grad l
  have H:=average_error (div_nonneg cp square.le) G j k kn
  have W(n:ℕ):win p n k≤1:=by rw[show win p n k=(μ:Measure ℕ).real (Set.Ico n (n+k)) from measure_nat_window _ _ _];exact measureReal_le_one
  have D:(win p j k+win p (j+1) k)/(k:ℝ)≤2/(k:ℝ):=div_le_div_of_nonneg_right (by linarith only[W j,W (j+1)]) kp.le
  have A:paired p j ≤ 2/(k:ℝ)+(k:ℝ)*(C/s^2):=by linarith only[(abs_le.mp H).1,D]
  have B: s*(2/(k:ℝ))≤4:=by rw[←mul_div_assoc,div_le_iff₀ kp];linarith
  have B':s*((k:ℝ)*(C/s^2))≤C:=by
    calc _ ≤ s*(s*(C/s^2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right K (div_nonneg cp square.le)) s0.le
         _ = C:=by field_simp [s0.ne']
  change s*paired p j ≤ _
  exact (mul_le_mul_of_nonneg_left A s0.le).trans (by rw [mul_add];exact add_le_add B B')

#print axioms uniform_paired_atom_cap
end KiwiLean.R007.PartitionSmooth

