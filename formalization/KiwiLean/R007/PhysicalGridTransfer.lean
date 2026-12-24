import KiwiLean.R007.NonnegativeGridTransfer
import KiwiLean.R007.PhysicalHardLaw
import KiwiLean.R007.PhysicalPowerPair
/-! Return the continuum comparison to its original physical cutoff. This is the survival probability for the literal difference of two independent physical white-noise integrals with weight min(1,k/x)/(2√k); the cutoff goes to infinity in the original scale. No assertion about unapproximated Boltzmann arrays is made. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
def PhysicalPersistence {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) : Prop :=
  ∃ (θ C : ℝ) (U : ℝ → ℝ → Ω → ℝ), 0<θ ∧ 0<C ∧
      (∀ T t, Measurable (U T t)) ∧ (∀ T w, Continuous (fun t => U T t w)) ∧
      (∀ T t, (fun w => (J (physicalLoad T t) w-J (whiteMirror (physicalLoad T t)) w)/sqrt 2) =ᵐ[P] U T t) ∧
      let A := fun N : ℝ => {w | ∀ x ∈ Icc 1 N, 0≤U (log N) (log x) w}
      Tendsto (fun N => N^θ*P.real (A N)) atTop (𝓝 C) ∧
      Tendsto (fun N => N^(2*θ)*(P.prod P).real (A N ×ˢ A N)) atTop (𝓝 (C^2))

theorem physical_of_positive_grid {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (gridLim : ∃ θ C : ℝ, 0<θ ∧ 0<C ∧ Tendsto (fun t => exp (θ*t)*P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}) atTop (𝓝 C)) :
    PhysicalPersistence J := by
  choose U hm hc he using physical_continuous_reference law
  obtain ⟨θ,C,V,hθ,hC,_,cv,ev,H,_⟩:=nonnegative_of_positive_grid law gridLim
  refine ⟨θ,C,U,hθ,hC,hm,hc,he,physical_power_pair U (θ:=θ) (C:=C) (H.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  exact congrArg (fun z:ℝ≥0∞=>exp (θ*T)*z.toReal) (physical_positive_path_mass law U V hc cv he ev T ht).symm
#print axioms physical_of_positive_grid
end KiwiLean.R007.Gaussian
