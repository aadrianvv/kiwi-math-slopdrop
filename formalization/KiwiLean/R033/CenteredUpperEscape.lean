import KiwiLean.R033.FourWallStationary
import KiwiLean.R033.FourWallPrice

/-! Any escape estimate at unit relative error suffices for the
stationary upper comparison of strict negativity at full degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem centered_upper_of_escape (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (G : PathLaw stationary) {η : ℝ} (hp : 0 < η)
    (escape : ∀ᶠ L : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      let P := Measure.pi (fun _ : Fin 3 => W)
      P.real ((physicalTerminalWord F n ⁻¹' negativeDegree n) \ symmetricFourEvent F (terminalCut n) L η)
        ≤ 1 * P.real (symmetricFourEvent F (terminalCut n) 0 η)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree n) ≤
        C * (survival G.samples G.μ (log (terminalScale n)-log 2))^4 := by
  obtain ⟨L,hL,lp⟩ := (escape.and (eventually_ge_atTop 0)).exists
  obtain ⟨c,cp,upper⟩ := four_wall_stationary_upper G
  obtain ⟨b,bp,wall⟩ := four_wall_price lp hp
  refine ⟨(1+b)*c,by positivity,?_⟩
  filter_upwards [hL,eventually_ge_atTop 4] with n hn h4
  intro even
  let P := Measure.pi (fun _ : Fin 3 => W)
  let A := physicalTerminalWord F n ⁻¹' negativeDegree n
  let E := symmetricFourEvent F (terminalCut n) L η
  let B := symmetricFourEvent F (terminalCut n) 0 η
  have he : P.real (A \ E) ≤ 1 * P.real B := hn even
  have hw : P.real E ≤ b * P.real B := wall F W ind noise _ (by unfold terminalCut; omega)
  have sub : A ⊆ (A \ E) ∪ E := by
    intro z hz
    by_cases h : z ∈ E
    · exact Or.inr h
    exact Or.inl ⟨hz,h⟩
  have bound : P.real A ≤ (1+b) * P.real B := by
    rw [add_mul]
    exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans (add_le_add he hw)
  rw [←negativeDegree_mass P ν n (physicalTerminalWord F n) (degreeAssembly_law n ν W raw),mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_left (upper F W ind noise η n h4) (by positivity))

#print axioms centered_upper_of_escape
end KiwiLean.R033
