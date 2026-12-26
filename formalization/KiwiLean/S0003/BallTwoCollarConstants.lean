import Mathlib.Tactic
/-! Exact mesoscopic error constants: the inner Dirichlet debit costs
L^{-β}/ε (not ρ^β/h^d), and the large-collar squared-mass debit costs
ρ^β/(ε R^d), independently of the logarithmic inner separation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003

theorem two_collar_energy_coefficient (β:ℕ) (bp:0<β) {ρ L ε:ℝ} (rp:0<ρ) (lp:0<L) (ep:0<ε):
    (((β:ℝ)*50^β*ρ^β)/(ε*(ρ*L)^(β+2)))*
      (4*(2*(ρ*L))^2/(β:ℝ)) = 16*50^β/(ε*L^β) :=by
  have bn:(β:ℝ)≠0:=by exact_mod_cast bp.ne'
  rw [pow_add,mul_pow]
  field_simp
  ring

theorem two_collar_mass_coefficient (β:ℕ) {ρ L R ε:ℝ} (rp:0<ρ) (lp:0<L) (Rp:0<R) (ep:0<ε):
    (((β:ℝ)*50^β*ρ^β)/(ε*(ρ*L)^(β+2)))*
      (4*(2*(ρ*L))^(β+2)/R^(β+2)) =
      (4*2^(β+2)*(β:ℝ)*50^β*ρ^β)/(ε*R^(β+2)) :=by
  rw [mul_pow 2 (ρ*L) (β+2)]
  field_simp

#print axioms two_collar_energy_coefficient
#print axioms two_collar_mass_coefficient
end KiwiLean.S0003
