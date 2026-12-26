import Mathlib.Analysis.Calculus.Deriv.Basic

namespace KiwiLean.R405
open Filter
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nonzero derivative of an actual regular parametrization gives a
linear lower bound from its true center, without a globally injective chart. -/
theorem regular_arc_lower {γ : ℝ→E} {c : ℝ} {v : E}
    (hv : HasDerivAt γ v c) (hn : v≠0) :
    ∀ᶠ t in 𝓝 c, (‖v‖/2)* |t-c|≤‖γ t-γ c‖ := by
  have hpos : 0<‖v‖/2 := div_pos (norm_pos_iff.mpr hn) zero_lt_two
  filter_upwards [hv.isLittleO.bound hpos] with t ht
  have K : ‖(t-c) • v‖≤‖γ t-γ c‖+‖γ t-γ c-(t-c) • v‖ := by
    have H' := norm_sub_le (γ t-γ c) (γ t-γ c-(t-c) • v)
    rwa [sub_sub_cancel] at H'
  rw [norm_smul,Real.norm_eq_abs] at K
  rw [Real.norm_eq_abs] at ht
  have E : |t-c| *‖v‖=(‖v‖/2)* |t-c|+(‖v‖/2)* |t-c| := by
    rw [←add_mul,add_halves,mul_comm]
  have L := K.trans (add_le_add_right ht ‖γ t-γ c‖)
  rw [E] at L
  exact (add_le_add_iff_right _).mp L

#print axioms regular_arc_lower
end
end KiwiLean.R405
