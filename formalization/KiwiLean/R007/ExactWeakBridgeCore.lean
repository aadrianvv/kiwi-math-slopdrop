import KiwiLean.R007.TwoGeometricBridgeWeight
import KiwiLean.R007.CompactLocalLimit
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.ContinuousMap.Bounded.Normed
/-! Pairing the actual two-lattice local limit with varying outside laws.
Hundreds of terminal marks may live on a different finite product in
each row. No common-space realization or conditional independence of
the retained record is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal BoundedContinuousFunction

theorem normal_density_bound (x:ℝ): ‖normalDensity x‖≤normalDensity 0:=by
  unfold normalDensity
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [zero_pow (by decide:2≠0),neg_zero,zero_div,exp_zero,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_right (sqrt_nonneg _) (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

def boundedNormal : ℝ→ᵇℝ:=BoundedContinuousFunction.ofNormedAddCommGroup normalDensity
  (by unfold normalDensity;fun_prop) (normalDensity 0) normal_density_bound

def latticePosition(s:ReserveSequence)(j r:ℕ):ℝ:=
  (chargeMean (s.b j) (s.p j)-((s.target j-r:ℕ):ℝ))/s.sd j

theorem exact_local_positions (s:ReserveSequence)(K:Set ℝ)(kc:IsCompact K){ε:ℝ}(e:0<ε):
    ∀ᶠ j in atTop,∀r,r≤s.target j→latticePosition s j r∈K→
     |s.sd j*residualMass (s.law j) (s.target j) r-normalDensity (latticePosition s j r)|≤ε:=by
  have H:=terminal_compact_uniform s.N s.b s.p s.hN s.hdiv s.hδ s.hρ s.ha s.hB s.hp s.hr s.hw s.hW K kc ε e
  filter_upwards [H] with j hj
  intro r hr hrk
  rw [residualMass,ite_eq_left hr]
  exact (hj (s.target j-r) hrk).le

theorem lattice_product_error {a b u v A B ε:ℝ}(ep:0≤ε)(eb:|b|≤B)(eu:|u|≤A)
    (du:|a-u|≤ε)(dv:|b-v|≤ε):|a*b-u*v|≤ε*(A+B):=by
  calc _=|(a-u)*b+u*(b-v)|:=by congr 1;ring
       _≤|(a-u)*b|+|u*(b-v)|:=abs_add_le .. 
       _≤ε*B+A*ε:=by
         simp only [abs_mul]
         exact add_le_add (mul_le_mul du eb (abs_nonneg _) ep)
           (mul_le_mul eu dv (abs_nonneg _) ((abs_nonneg _).trans eu))
       _=_:=by ring

theorem weak_bounded_observable {E Ω':Type*}{Ω:ℕ→Type*}
    [TopologicalSpace E][MeasurableSpace E][BorelSpace E]
    [∀j,MeasurableSpace (Ω j)][MeasurableSpace Ω']
    (μ:∀j,Measure (Ω j))[∀j,IsProbabilityMeasure (μ j)](ν:Measure Ω')[IsProbabilityMeasure ν]
    (X:∀j,Ω j→E)(Z:Ω'→E)(weak:TendstoInDistribution X atTop Z μ ν)(F:E→ᵇℝ):
    Tendsto (fun j=>∫x,F (X j x) ∂μ j) atTop (𝓝 (∫z,F (Z z) ∂ν)):=by
  have W:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak.tendsto F
  have V:∀j,(∫x,F x ∂(μ j).map (X j))=∫x,F (X j x) ∂μ j:=fun j=>
    integral_map (weak.forall_aemeasurable j) F.continuous.aestronglyMeasurable
  have V':(∫x,F x ∂ν.map Z)=∫x,F (Z x) ∂ν:=
    integral_map weak.aemeasurable_limit F.continuous.aestronglyMeasurable
  change Tendsto (fun j=>∫x,F x ∂(μ j).map (X j)) atTop (𝓝 (∫x,F x ∂ν.map Z)) at W
  simp_rw [V,V'] at W;exact W

#print axioms exact_local_positions
#print axioms weak_bounded_observable
end KiwiLean.R007.BlockFourier.MacroBridge

