import KiwiLean.R007.PinIdentification
import KiwiLean.R007.PinBoxes
/-! Express both actual endpoint boxes as countable Gaussian orthant tests.
The pins read signed combinations of the two state coordinates; they are
not the position values of the endpoint states. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
def leftRead (z : State) : ℝ := ((z 0)-(z 1))/2
def rightRead (z : State) : ℝ := ((z 0)+(z 1))/2
private theorem lpin_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (t : ℝ) :
    ⇑(J (leftPin t)) =ᵐ[P] fun w => leftRead (state J hidden t w) := by
  let A := J ((hidden 0).load t)
  let B := J ((hidden 1).load t)
  rw [leftPin,map_smul,map_sub]
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (A-B), Lp.coeFn_sub A B] with w H K
  change ((1/2:ℝ) • (A-B)) w = (A w-B w)/2
  rw [H]
  change 1/2 * (A-B) w = _
  rw [K]
  ring
private theorem rpin_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (t : ℝ) :
    ⇑(J (rightPin t)) =ᵐ[P] fun w => rightRead (state J hidden t w) := by
  let A := J ((hidden 0).load t)
  let B := J ((hidden 1).load t)
  rw [rightPin,map_smul,map_add]
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (A+B), Lp.coeFn_add A B] with w H K
  change ((1/2:ℝ) • (A+B)) w = (A w+B w)/2
  rw [H]
  change 1/2 * (A+B) w = _
  rw [K]
  ring

private abbrev Test := ℚ ⊕ (Bool × Bool)
private def pick : Test → ℚ ⊕ Bool := Sum.elim Sum.inl (fun p => Sum.inr p.1)
private def sign : Test → ℝ := Sum.elim (fun _ => 1) (fun p => if p.2 then 1 else -1)
private def wall (a b : ℝ) : Test → ℝ := Sum.elim (fun _ => 0) (fun p => if p.2 then b else -a)
private theorem set_of_tests {H Ω : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} (J : H →ₗᵢ[ℝ] (Lp ℝ 2 P)) (v : ℚ ⊕ Bool → H) (a b : ℝ) :
    {w | ∀ i, J (sign i • v (pick i)) w ≤ wall a b i} =ᵐ[P]
    {w | (∀ q : ℚ, J (v (.inl q)) w ≤ 0) ∧ ∀ e : Bool, J (v (.inr e)) w ∈ Icc a b} := by
  have K (i : Test) : ⇑(J (sign i • v (pick i))) =ᵐ[P] fun w => sign i * J (v (pick i)) w := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [ae_all_iff.mpr K] with w hw
  change (∀ i, J (sign i • v (pick i)) w ≤ wall a b i) = _
  simp_rw [hw]
  apply propext
  constructor
  · intro h
    refine ⟨fun q => ?_,fun e => ⟨?_,?_⟩⟩
    · simpa [pick,sign,wall] using h (.inl q)
    · simpa [pick,sign,wall] using h (.inr (e,false))
    · simpa [pick,sign,wall] using h (.inr (e,true))
  · rintro ⟨h,h'⟩ (i | ⟨e,j⟩)
    · simpa [pick,sign,wall] using h i
    · cases j
      · simpa [pick,sign,wall] using (h' e).1
      · simpa [pick,sign,wall] using (h' e).2

theorem equal_rectangle {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P')
    {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    let Z := state J' hidden
    P.real (freeGrid J T ∩ whiteBox J T a b) =
      (P'.restrict (window Z readout (grid T) 0)).real
        (((leftRead ∘ Z 0) ⁻¹' Icc a b) ∩ ((rightRead ∘ Z T) ⁻¹' Icc a b)) := by
  let Z := state J' hidden
  have hm : MeasurableSet (((leftRead ∘ Z 0) ⁻¹' Icc a b) ∩ ((rightRead ∘ Z T) ⁻¹' Icc a b)) := by
    have l : Measurable leftRead := by unfold leftRead;fun_prop
    have r : Measurable rightRead := by unfold rightRead;fun_prop
    exact ((l.comp (state_meas J' hidden 0)) measurableSet_Icc).inter ((r.comp (state_meas J' hidden T)) measurableSet_Icc)
  rw [measureReal_restrict_apply hm]
  apply congrArg ENNReal.toReal
  have H := signed_grid_tests law law' hT pick sign (wall a b)
  rw [measure_congr (set_of_tests J (whiteFamily T) a b),measure_congr (set_of_tests J' (causalFamily T) a b)] at H
  refine H.trans (measure_congr ?_)
  filter_upwards [lpin_ae J' 0,rpin_ae J' T] with w L R
  change ((∀ q, J' ((hidden 0).load (grid T q)) w ≤ 0) ∧
    ∀ e : Bool, J' (if e then rightPin T else leftPin 0) w ∈ Icc a b) =
    ((leftRead (Z 0 w) ∈ Icc a b ∧ rightRead (Z T w) ∈ Icc a b) ∧
      ∀ q, J' ((hidden 0).load (0+grid T q)) w ≤ 0)
  simp only [zero_add,Bool.forall_bool,ite_false,ite_true,L,R]
  tauto
#print axioms equal_rectangle
end KiwiLean.R007.Gaussian
