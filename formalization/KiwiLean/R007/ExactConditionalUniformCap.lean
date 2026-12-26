import KiwiLean.R007.ExactConditionalTwoStep
import KiwiLean.R007.ExactLatticeAtomCap
import KiwiLean.R007.ExactMarkedSideMixture

/-! A true all-cut-preserving smoothing price, uniformly in *all* target
areas and macroscopic sides. The factor P(all comparisons) is retained
even when this event is polynomially rare. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set PartitionSmooth
open scoped ENNReal NNReal Topology

theorem macroscopic_rare_pair_cap (M:ℕ→ℝ)(p:∀n,0<M n)(hi:Tendsto M atTop atTop)
    {b:ℝ}(bp:0<b):
    ∃A:ℝ,0<A ∧ ∀ᶠ n in atTop, ∀d:ℕ, b/2*M n<d→ ∀j:ℕ,
       (M n*sqrt (M n))*(jointAtom (p n) d j+jointAtom (p n) d (j+1)) ≤ A*signPrice (p n) d:=by
  obtain ⟨C,cp,H⟩:=macroscopic_posterior_gradient M p hi bp
  have large:Tendsto (fun n=>M n*sqrt (M n)) atTop atTop:=
    Filter.Tendsto.atTop_mul_atTop₀ hi (tendsto_sqrt_atTop.comp hi)
  refine ⟨4+C,by linarith,?_⟩
  filter_upwards [H,large.eventually_ge_atTop 2] with n hn sn
  intro d hd j
  have B:=uniform_paired_atom_cap (sizeGivenCutsLaw (p n) d) sn cp.le (hn d hd) j
  have pos:0<signPrice (p n) d:=ENNReal.toReal_pos (all_signs_nonzero _ _) (measure_ne_top _ _)
  simp only [size_posterior_atom,←add_div,←mul_div_assoc] at B
  exact (div_le_iff₀ pos).mp B

#print axioms macroscopic_rare_pair_cap
end KiwiLean.R007.BlockFourier.Temperature
