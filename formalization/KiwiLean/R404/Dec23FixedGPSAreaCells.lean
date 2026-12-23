import KiwiLean.R404.Dec23AreaAtomTests
import KiwiLean.R404.Dec23FixedCartesianDeck
/-! Raw physical root and outer weights are GPS's *fixed* Borel patch
observables: never an R-dependent test, approximate polygon, or random
annulus. Integer flooring at the root and outer window cancels exactly. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

def patchCoordinate (x:ℝ×ℝ)(i:Fin 2):ℝ:=
  ![(areaAxialChart.symm x).re,(areaAxialChart.symm x).im] i

def fixedGpsTile {m:ℕ}(β h:ℝ)(j:CartesianDeck m):Set (ℝ×ℝ):={x|‖x‖≤β/20 ∧
   ∀i:Fin 2,(j i:ℝ)≤patchCoordinate x i/(2*h) ∧ patchCoordinate x i/(2*h)<(j i:ℝ)+1}

theorem measurable_fixedGpsTile {m:ℕ}(β h:ℝ)(j:CartesianDeck m):MeasurableSet (fixedGpsTile β h j):=by
  have P (i:Fin 2):Continuous (fun x=>patchCoordinate x i):=by
    fin_cases i
    · exact Complex.continuous_re.comp areaAxialChart.symm.continuous
    · exact Complex.continuous_im.comp areaAxialChart.symm.continuous
  unfold fixedGpsTile
  simp only [setOf_and,setOf_forall]
  exact (measurableSet_le continuous_norm.measurable measurable_const).inter
    (MeasurableSet.iInter (fun i=>(measurableSet_le measurable_const ((P i).div_const _).measurable).inter
      (measurableSet_lt ((P i).div_const _).measurable measurable_const)))

theorem fixedGpsTile_exact {m:ℕ}{β h R A:ℝ}(bp:0≤β)(hp:0<h)(rp:0<R)
    (A0:0≤A)(size:A/(2*h)+1≤(m:ℝ))
    (inside:∀z∈reservoirCore 0 ⌊β*R⌋₊,‖scaledEquilateral R z‖≤A)
    (j:CartesianDeck m)(z:Site):
     areaPoint R z∈fixedGpsTile β h j ↔ z∈reservoirCore 0 ⌊β*R⌋₊ ∧ deckIndex m R h z=j:=by
  have coord (i:Fin 2):patchCoordinate (areaPoint R z) i=(scaledEquilateral R z) i:=by
    unfold patchCoordinate areaPoint
    rw [areaAxialChart.symm_apply_apply]
    fin_cases i <;> rfl
  change (‖areaPoint R z‖≤β/20 ∧ _) ↔ _
  rw [←site_in_fixed_axial_core z rp bp]
  apply and_congr_right
  intro zw
  have uq:=deckIndex_uncut hp A0 size (inside z zw)
  constructor
  · intro test
    funext i
    apply Subtype.ext
    rw [uq i]
    apply Int.floor_eq_iff.mpr
    simpa only [coord i] using test i
  · intro ij i
    rw [coord i]
    apply Int.floor_eq_iff.mp
    change scaledAddress R h z i=(j i:ℤ)
    exact (uq i).symm.trans (congrArg (fun w:CartesianDeck m=>(w i:ℤ)) ij)

theorem exact_old_circle_weight {m:ℕ}{β h R A e b:ℝ}(bp:0≤β)(hp:0<h)(rp:0<R)
    (A0:0≤A)(size:A/(2*h)+1≤(m:ℝ))(he:2*h≤e)(eb:e≤b/4)
    (inside:∀z∈reservoirCore 0 ⌊β*R⌋₊,‖scaledEquilateral R z‖≤A)
    (a:ℝ≥0)(j:CartesianDeck m)(v:ArmLabels):
    (gpsPhysicalArea R b (deckCenter h j) a (shortcutThresholdConfig critical v)).toMeasure.real (fixedGpsTile β h j)=
    (a:ℝ)*criticalCellWeight (reservoirCore 0 ⌊β*R⌋₊) (deckIndex m R h)
      (oldCircleGate (deckCenter h) (deckIndex m R h) R b v) j:=by
  apply critical_weight_is_fixed_measure _ _ R b a _ _ (measurable_fixedGpsTile _ _ _) j
    (fixedGpsTile_exact bp hp rp A0 size inside j)
  intro z zw zj
  have ow:=fixed_deck_contains_every_site hp he A0 size (inside z zw)
  rw [zj] at ow
  have cv:R • asComplex (scaledEquilateral R z)=center z:=by
    change R • (R⁻¹ • center z)=center z
    rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  rw [←cv,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,asComplex_dist]
  exact (mul_le_mul_of_nonneg_left ((show dist _ _≤e from ow).trans eb) rp.le).trans_eq (by ring)

#print axioms measurable_fixedGpsTile
#print axioms exact_old_circle_weight
end KiwiLean.R404.Triangular.RecordCross
end
