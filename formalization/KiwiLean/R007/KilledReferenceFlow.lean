import KiwiLean.R007.KilledReference
import KiwiLean.P4a.PerronWindow
import KiwiLean.P4a.PerronAsymptotic

/-! A rank-one exponential expansion for the *actual* continuously killed
two-dimensional realization of the cusp covariance. The ambient measure is
the Gaussian on the negative-readout half-space; the pair laws are literal
restrictions of the given common realization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
theorem hidden_negative_nonzero : (noise (Fin 2)).restrict (negative readout) ≠ 0 := by
  have hr : HasLaw readout (gaussianReal 0 1) (noise (Fin 2)) := coord_law (0 : Fin 2)
  intro he
  have hm : (noise (Fin 2)) (negative readout) = 0 := by
    rw [← Measure.restrict_apply_univ,he]; rfl
  have hs : gaussianReal 0 1 (Iio 0) = 0 := by
    rw [← hr.map_eq,Measure.map_apply_of_aemeasurable hr.aemeasurable measurableSet_Iio]
    exact hm
  exact (isOpen_Iio.measure_pos volume (nonempty_Iio : (Iio (0:ℝ)).Nonempty)).ne'
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero hs)

include law in
theorem causal_killed_asymptotic :
    let Z := state J hidden
    let ν := (noise (Fin 2)).restrict (negative readout)
    ∃ (T : ℝ → Perron.Op ν) (K : ℝ → State × State → ℝ)
      (θ δ C : ℝ) (f g : Perron.V ν), Perron.Asymptotic T θ δ C f g ∧
        (∀ t > 0, KernelAction ν (K t) (T t)) ∧
        ∀ t > 0, (P.restrict (window Z readout (grid t) 0)).map (fun ω => (Z 0 ω,Z t ω)) =
          (ν.prod ν).withDensity (fun p => ENNReal.ofReal (K t p)) := by
  let Z := state J hidden
  have hr : Measurable readout := measurable_pi_apply (0 : Fin 2)
  have Dm : MeasurableSet (negative readout) := measurableSet_lt hr measurable_const
  have nz : (noise (Fin 2)).restrict (negative readout) ≠ 0 :=
    hidden_negative_nonzero
  obtain ⟨B,hB,cB,eB⟩ := hidden_continuous law
  obtain ⟨hm,hs⟩ := actual_markov_state J law
  have e : ∀ s, B s =ᵐ[P] readout ∘ Z s := fun s => (eB s).symm
  obtain ⟨T,K,hflow,ha,_,klaw⟩ := hm.perron hs (state_meas J hidden)
    (hidden_marginal law) hr e cB Dm nz
    (fun t ht => by simpa only [zero_add] using hidden_killed law 0 ht)
  obtain ⟨θ,δ,C,f,g,asymptotic⟩ := hflow.asymptotic
  exact ⟨T,K,θ,δ,C,f,g,asymptotic,ha,klaw⟩

#print axioms causal_killed_asymptotic
end KiwiLean.R007.Gaussian
