import KiwiLean.R412.ShapeGrid

/-!
# R412: the window radius for one bin

The U bound applies to each graph edge. The L bound applies to each
nonwrapping label in a band of upper endpoint 2r. The extra 4U permits
returning to one fixed point of the bin before applying the three-window
argument; it costs no more than 4U times r since r ≥ 1.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Scheme

variable {X J I E : Type*} {B Z : Type} [Fintype X] (R : Scheme X J I B Z E)

def U : ℝ := 10*(R.b:ℝ)^2*R.amp*R.T₀

def L : ℝ := 4*R.b*(4*R.amp*R.T₀*(2*(1000000*R.Δ)*R.b+200*R.Δ)+2*R.lip)

def windows : ℕ := ⌈R.L + 4*R.U⌉₊

theorem U_nonneg : 0 ≤ R.U := by
  unfold U amp Perturbation.amplification T₀
  positivity

theorem L_nonneg : 0 ≤ R.L := by
  unfold L amp Perturbation.amplification T₀ lip
  positivity

theorem windows_ge : R.L + 4*R.U ≤ R.windows := Nat.le_ceil _

#print axioms windows_ge
end KiwiLean.R412.Routing.Scheme
